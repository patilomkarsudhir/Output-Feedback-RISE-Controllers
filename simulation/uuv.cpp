// Six-degree-of-freedom unmanned underwater vehicle benchmark for the output-feedback RISE controller.
// Kinematics: eta-dot = J(eta) nu. Dynamics: M nu-dot + C(nu) nu + D(nu) nu = tau, M = diag(m_1..m_6),
// D(nu) = diag(d_i1 + d_i2 |nu_i|), neutrally buoyant. Manuscript form (1): x = eta, tau = M J^{-1}(x) u,
// f = J-dot nu - J M^{-1} (C(nu) nu + D(nu) nu) with nu = J^{-1}(x) x-dot. Only eta is used by the controller.
// Names (code -> manuscript): ks = k, be = beta_1, ao = alpha_3, bo = beta_2, x[12..17] = x-hat,
// x[18..23] = nu (observer), x[24..29] = mu. Closed loop integrated by fixed-step RK4.
// mode 0: developed controller; mode 1: developed controller with beta_1 = 0; mode 2: state-feedback RISE.
// Usage: ./uuv alpha_1 alpha_2 k beta_1 alpha_3 beta_2 mode step horizon output [log_interval]
#include <cmath>
#include <cstdio>
#include <cstdlib>
static const double m[6]={215,265,265,40,80,80},d1[6]={70,100,200,30,50,50},d2[6]={100,200,50,50,100,100};
struct G{double a1,a2,ks,be,ao,bo;int mode;};
static inline double sg(double x){return (x>0)-(x<0);}
static void ref(double t,double*q,double*dq,double*ddq){
  for(int i=0;i<6;i++){q[i]=dq[i]=ddq[i]=0;}
  q[0]=2*cos(0.5*t);dq[0]=-sin(0.5*t);ddq[0]=-0.5*cos(0.5*t);
  q[1]=2*sin(0.5*t);dq[1]=cos(0.5*t);ddq[1]=-0.5*sin(0.5*t);
  q[2]=0.1*t;dq[2]=0.1;q[5]=-0.125*t;dq[5]=-0.125;}
static void Jmat(const double*e,double J[6][6]){
  double cf=cos(e[3]),sf=sin(e[3]),ct=cos(e[4]),st=sin(e[4]),cp=cos(e[5]),sp=sin(e[5]),tt=st/ct;
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)J[i][j]=0;
  J[0][0]=cp*ct;J[0][1]=-sp*cf+cp*st*sf;J[0][2]=sp*sf+cp*cf*st;
  J[1][0]=sp*ct;J[1][1]=cp*cf+sf*st*sp;J[1][2]=-cp*sf+st*sp*cf;
  J[2][0]=-st;J[2][1]=ct*sf;J[2][2]=ct*cf;
  J[3][3]=1;J[3][4]=sf*tt;J[3][5]=cf*tt;J[4][4]=cf;J[4][5]=-sf;J[5][4]=sf/ct;J[5][5]=cf/ct;}
// J^{-1} v : R^T on the linear block, T^{-1} on the angular block
static void Jinv(const double*e,const double*v,double*o){
  double J[6][6];Jmat(e,J);
  for(int i=0;i<3;i++)o[i]=J[0][i]*v[0]+J[1][i]*v[1]+J[2][i]*v[2];
  double cf=cos(e[3]),sf=sin(e[3]),ct=cos(e[4]),st=sin(e[4]);
  o[3]=v[3]-st*v[5];o[4]=cf*v[4]+sf*ct*v[5];o[5]=-sf*v[4]+cf*ct*v[5];}
static void mul(const double J[6][6],const double*v,double*o){for(int i=0;i<6;i++){o[i]=0;for(int j=0;j<6;j++)o[i]+=J[i][j]*v[j];}}
// h = C(nu) nu + D(nu) nu
static void hyd(const double*n,double*h){
  double a[3]={m[0]*n[0],m[1]*n[1],m[2]*n[2]},b[3]={m[3]*n[3],m[4]*n[4],m[5]*n[5]};
  const double*n1=n,*n2=n+3;
  // -S(a) n2 = n2 x a ... -S(a)v = -(a x v)
  h[0]=-(a[1]*n2[2]-a[2]*n2[1]);h[1]=-(a[2]*n2[0]-a[0]*n2[2]);h[2]=-(a[0]*n2[1]-a[1]*n2[0]);
  h[3]=-(a[1]*n1[2]-a[2]*n1[1])-(b[1]*n2[2]-b[2]*n2[1]);
  h[4]=-(a[2]*n1[0]-a[0]*n1[2])-(b[2]*n2[0]-b[0]*n2[2]);
  h[5]=-(a[0]*n1[1]-a[1]*n1[0])-(b[0]*n2[1]-b[1]*n2[0]);
  for(int i=0;i<6;i++)h[i]+=(d1[i]+d2[i]*fabs(n[i]))*n[i];}
// x = [eta(6) nu_body(6) xhat(6) nu_obs(6) mu(6)]
static void field(const G&g,double t,const double*x,double*dx,double*tauo,double*uo){
  double q[6],dq[6],ddq[6],J[6][6],ed[6],u[6],v[6],tau[6],h[6];ref(t,q,dq,ddq);
  Jmat(x,J);mul(J,x+6,ed);
  for(int i=0;i<6;i++){
    double e1=x[i]-q[i],xt=x[i]-x[12+i];
    double vh=(g.mode==2)?ed[i]:g.ao*xt+x[18+i];
    double e2h=vh-dq[i]+g.a1*e1;
    u[i]=ddq[i]+g.a1*g.a1*e1-(g.a1+g.a2)*e2h-(g.ks*e2h+x[24+i]);
    dx[i]=ed[i];
    dx[12+i]=x[18+i]+2*g.ao*xt;dx[18+i]=u[i]+(g.ao*g.ao+1)*xt+g.bo*sg(xt);
    dx[24+i]=g.ks*(g.a1+g.a2+g.ks)*e2h+g.be*sg(e2h);}
  Jinv(x,u,v);hyd(x+6,h);
  for(int i=0;i<6;i++){tau[i]=m[i]*v[i];dx[6+i]=(tau[i]-h[i])/m[i];if(tauo)tauo[i]=tau[i];if(uo)uo[i]=u[i];}
}
int main(int argc,char**argv){
  G g;g.a1=atof(argv[1]);g.a2=atof(argv[2]);g.ks=atof(argv[3]);g.be=atof(argv[4]);
  g.ao=atof(argv[5]);g.bo=atof(argv[6]);g.mode=atoi(argv[7]);
  double h=atof(argv[8]),T=atof(argv[9]);const char*out=argv[10];
  double x[30]={0},q[6],dq[6],ddq[6];ref(0,q,dq,ddq);
  x[0]=-0.5;x[1]=-0.5;x[2]=-0.5;                 // eta(0) = (-0.5,-0.5,-0.5,0,0,0), nu(0) = 0
  for(int i=0;i<6;i++){x[12+i]=x[i];x[18+i]=dq[i];} // xhat(0) = x(0), observer nu(0) = xd-dot(0), mu(0) = 0
  FILE*fp=fopen(out,"w");
  fprintf(fp,"t");for(int i=1;i<=6;i++)fprintf(fp,",e%d",i);for(int i=1;i<=6;i++)fprintf(fp,",de%d",i);
  for(int i=1;i<=6;i++)fprintf(fp,",tau%d",i);for(int i=1;i<=6;i++)fprintf(fp,",f%d",i);for(int i=1;i<=6;i++)fprintf(fp,",mu%d",i);
  fprintf(fp,",x,y,z,theta,et2n,xtn\n");
  double ldt=(argc>11)?atof(argv[11]):1e-2; // optional logging interval (default 10 ms)
  long N=(long)llround(T/h),stride=(long)llround(ldt/h);
  static double k1[30],k2[30],k3[30],k4[30],y[30],tau[6],u[6];
  for(long n=0;n<=N;n++){
    double t=n*h;
    if(n%stride==0){
      field(g,t,x,k1,tau,u);ref(t,q,dq,ddq);
      double f[6],et=0,xtn=0;
      for(int i=0;i<6;i++){f[i]=0;}
      // f = eta-ddot - u, with eta-ddot from a central difference of eta-dot = J nu along the vector field
      {double dl=1e-6,yp[30],ym[30],J[6][6],ep[6],em[6];
       for(int i=0;i<30;i++){yp[i]=x[i]+dl*k1[i];ym[i]=x[i]-dl*k1[i];}
       Jmat(yp,J);mul(J,yp+6,ep);Jmat(ym,J);mul(J,ym+6,em);
       for(int i=0;i<6;i++)f[i]=(ep[i]-em[i])/(2*dl)-u[i];}
      fprintf(fp,(ldt<1e-2)?"%.4f":"%.2f",t);
      for(int i=0;i<6;i++)fprintf(fp,",%.9e",x[i]-q[i]);
      for(int i=0;i<6;i++)fprintf(fp,",%.9e",k1[i]-dq[i]);
      for(int i=0;i<6;i++)fprintf(fp,",%.9e",tau[i]);
      for(int i=0;i<6;i++)fprintf(fp,",%.9e",f[i]);
      for(int i=0;i<6;i++)fprintf(fp,",%.9e",x[24+i]);
      for(int i=0;i<6;i++){double xt=x[i]-x[12+i];double vh=(g.mode==2)?k1[i]:g.ao*xt+x[18+i];et+=(k1[i]-vh)*(k1[i]-vh);xtn+=xt*xt;}
      fprintf(fp,",%.9e,%.9e,%.9e,%.9e,%.9e,%.9e\n",x[0],x[1],x[2],x[4],sqrt(et),sqrt(xtn));
      if(!std::isfinite(x[0])||fabs(x[0])>1e3||fabs(x[4])>1.5){fprintf(stderr,"diverged t=%g\n",t);break;}
    }
    field(g,t,x,k1,0,0);for(int i=0;i<30;i++)y[i]=x[i]+0.5*h*k1[i];
    field(g,t+0.5*h,y,k2,0,0);for(int i=0;i<30;i++)y[i]=x[i]+0.5*h*k2[i];
    field(g,t+0.5*h,y,k3,0,0);for(int i=0;i<30;i++)y[i]=x[i]+h*k3[i];
    field(g,t+h,y,k4,0,0);for(int i=0;i<30;i++)x[i]+=h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
  }
  fclose(fp);return 0;}
