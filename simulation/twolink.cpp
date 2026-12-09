// Two-link manipulator benchmark for the output-feedback RISE controller.
// Names (code -> manuscript): q = x, qd = x_d, vhat = nu + alpha_3 x-tilde, ks = k, be = beta_1,
// ao = alpha_3, bo = beta_2, observer state = nu, RISE integral = mu.
// Plant: M(q) qdd + Vm(q,qd) qd + Fd qd = tau + tau_d(t), inertia matrix known, tau = M(q) u.
// Errors: e1 = q - qd, e2hat = vhat - qd_dot + alpha1 e1. Closed loop integrated by fixed-step RK4.
// mode 0: developed output-feedback RISE controller
// mode 1: same controller with beta = 0 in the RISE update
// mode 2: state-feedback RISE controller (velocity measured, no observer)
// Usage: ./twolink alpha_1 alpha_2 k beta_1 alpha_3 beta_2 mode step horizon output e_pos(0) xdot(0) [log_interval]
#include <cmath>
#include <cstdio>
#include <cstdlib>
static const double p1=3.473,p2=0.196,p3=0.242,fd1=5.3,fd2=1.1;
struct G{double a1,a2,ks,be,ao,bo;int mode;};
static inline double sg(double x){return (x>0)-(x<0);}
static void ref(double t,double*qd,double*dqd,double*ddqd){
  double s=sin(t),c=cos(t),w=0.25*exp(-s);
  qd[0]=w*s;qd[1]=w*c;dqd[0]=w*c*(1-s);dqd[1]=-w*(c*c+s);
  ddqd[0]=w*(s*s-s*s*s-2*c*c);ddqd[1]=w*c*(3*s-s*s);}
static void unc(double t,const double*q,const double*dq,double*f){
  double c=cos(q[1]),s=sin(q[1]);
  double M11=p1+2*p3*c,M12=p2+p3*c,M22=p2,det=M11*M22-M12*M12;
  double b1=2.0*sin(1.5*t)-(-p3*s*dq[1]*dq[0]-p3*s*(dq[0]+dq[1])*dq[1])-fd1*dq[0];
  double b2=2.0*cos(1.5*t)-(p3*s*dq[0]*dq[0])-fd2*dq[1];
  f[0]=(M22*b1-M12*b2)/det;f[1]=(-M12*b1+M11*b2)/det;}
// x = [q(2) dq(2) qhat(2) nu_o(2) nu(2)]
static void field(const G&g,double t,const double*x,double*dx,double*uo,double*fo){
  double qd[2],dqd[2],ddqd[2],f[2];ref(t,qd,dqd,ddqd);unc(t,x,x+2,f);
  for(int i=0;i<2;i++){
    double e1=x[i]-qd[i],qt=x[i]-x[4+i];
    double vh=(g.mode==2)?x[2+i]:g.ao*qt+x[6+i];
    double e2h=vh-dqd[i]+g.a1*e1;
    double u=ddqd[i]-g.a1*(vh-dqd[i])-(g.ks+g.a2)*e2h-x[8+i];
    dx[i]=x[2+i];dx[2+i]=f[i]+u;
    dx[4+i]=vh+g.ao*qt;dx[6+i]=u+(g.ao*g.ao+1)*qt+g.bo*sg(qt);
    dx[8+i]=g.ks*(g.a1+g.a2+g.ks)*e2h+g.be*sg(e2h);
    if(uo)uo[i]=u;if(fo)fo[i]=f[i];}
}
int main(int argc,char**argv){
  G g;g.a1=atof(argv[1]);g.a2=atof(argv[2]);g.ks=atof(argv[3]);g.be=atof(argv[4]);
  g.ao=atof(argv[5]);g.bo=atof(argv[6]);g.mode=atoi(argv[7]);
  double h=atof(argv[8]),T=atof(argv[9]);const char*out=argv[10];
  double ep=atof(argv[11]),ev=atof(argv[12]); // initial position error (rad) and initial velocity (rad/s)
  double x[10]={0},qd[2],dqd[2],ddqd[2];ref(0,qd,dqd,ddqd);
  x[0]=qd[0]+ep;x[1]=qd[1]-ep;x[2]=ev;x[3]=-ev;x[4]=x[0];x[5]=x[1];
  x[6]=dqd[0];x[7]=dqd[1]; // nu_o(0) = qd_dot(0)
  FILE*fp=fopen(out,"w");fprintf(fp,"t,e1,e2,de1,de2,vt1,vt2,tau1,tau2,ft1,ft2,qt1,qt2,f1,f2,mu1,mu2\n");
  double ldt=(argc>13)?atof(argv[13]):1e-3; // optional logging interval (default 1 ms)
  long N=(long)llround(T/h),stride=(long)llround(ldt/h);
  double k1[10],k2[10],k3[10],k4[10],y[10],u[2],f[2];
  for(long n=0;n<=N;n++){
    double t=n*h;
    if(n%stride==0){
      field(g,t,x,k1,u,f);ref(t,qd,dqd,ddqd);
      double c=cos(x[1]),M11=p1+2*p3*c,M12=p2+p3*c,M22=p2,vt[2];
      for(int i=0;i<2;i++){double qt=x[i]-x[4+i];double vh=(g.mode==2)?x[2+i]:g.ao*qt+x[6+i];vt[i]=x[2+i]-vh;}
      fprintf(fp,(ldt<1e-3)?"%.6f":"%.4f",t);
      fprintf(fp,",%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e,%.9e\n",x[0]-qd[0],x[1]-qd[1],
        x[2]-dqd[0],x[3]-dqd[1],vt[0],vt[1],M11*u[0]+M12*u[1],M12*u[0]+M22*u[1],f[0]-x[8],f[1]-x[9],x[0]-x[4],x[1]-x[5],f[0],f[1],x[8],x[9]);
      if(!std::isfinite(x[0])||fabs(x[0])>1e3){fprintf(stderr,"diverged t=%g\n",t);break;}
    }
    field(g,t,x,k1,0,0);for(int i=0;i<10;i++)y[i]=x[i]+0.5*h*k1[i];
    field(g,t+0.5*h,y,k2,0,0);for(int i=0;i<10;i++)y[i]=x[i]+0.5*h*k2[i];
    field(g,t+0.5*h,y,k3,0,0);for(int i=0;i<10;i++)y[i]=x[i]+h*k3[i];
    field(g,t+h,y,k4,0,0);for(int i=0;i<10;i++)x[i]+=h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
  }
  fclose(fp);return 0;}
