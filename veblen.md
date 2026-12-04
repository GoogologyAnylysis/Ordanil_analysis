# veblen函数
## 1.定义
### 1.1 二元版本
1.$T$:
-  $0\in T$
-  $(a,b)\in PT\times T\Rightarrow a+b\in T$
-  $(a,b)\in T^2\Rightarrow \varphi_a(b)\in T$

2.$PT\subset T$:
-  $0\in PT$
-  $(a,b)\in T\Rightarrow \varphi_a(b)\in PT $

3.对于 $x[n]:T\cdot On\to T$:
- 若 $n>\text{cof}(x)$:
- - $x[n]=x[\text{cof}(x)]$
- 若 $n=\text{cof}(x)$
- - $x[n]=x$
- 若 $x=0$:
- - $x[n]=0,\text{cof}(x)=0$
- 若 $x=a+b$: 
- -  $x[n]=a+b[n],\text{cof}(x)=\text{cof}(b)$
- 若 $x=\varphi_a(b)$:
- - 若 $a=0$:
- - - 若 $b=0$:
- - - - $x[n]=n,\text{cof}(x)=1$,记 $1=\varphi_0(0)$
- - - 若 $b=b'+1$,即$\text{cof}(b)=1$:
- - - - $x[0]=\varphi_a(b'),x[n+1]=x[n]+\varphi_a(b'),\text{cof}(x)=\omega$
- - 若 $a=a'+1$:
- - - 若 $b=0$:
- - - - $x[0]=\varphi_{a'}(0),x[n+1]=\varphi_{a'}(x[n]),\text{cof}(x)=\omega$
- - - 若 $b=b'+1$,即 $\text{cof}(b)=1$:
- - - - $x[0]=\varphi_{a}(b')+1,x[n+1]=\varphi_{a'}(x[n]),\text{cof}(x)=\omega$
- - 若 $\text{cof}(b)\ge\omega$:
- - - $x[n]=\varphi_{a}(b[n]),\text{cof}(x)=\text{cof}(b)$
- - 若 $\text{cof}(a)\ge\omega$:
- - - $x[n]=\varphi_{a[n]}(b),\text{cof}(x)=\text{cof}(a)$
  
4.对于$\mathcal{o}(x):T\to On$:
- 若 $x=0$:
- - $\mathcal{o}(x)=0$
- 若 $x=x'+1$,即$\text{cof}(x)=1$:
- - $\mathcal{o}(x)=\mathcal{o}(x')+1$
- 若 $\text{cof}(x)\ge\omega$:
- - $\mathcal{o}(x)[n]=\mathcal{o}(x[n]),\text{cf}(\mathcal{o}(x))=\text{cof}(x),\mathcal{o}(x)=sup\{\mathcal{o}(x)[n]\mid n < cf(\mathcal{o}(x))\}$




5.对于命题$x,y\in T,x> y$：
- 若 $x=0$:
- - $\nvdash x> y$
- 若 $y=0\land x\ne 0$:
- - $\vdash x> y$
- 若 $x = a + b,y = c + d$:
- - 若 $a > c$
- - - $\vdash x > y$
- - 若 $a = c$
- - - $\vdash x > y \leftrightarrow b > d$
- 若 $x=a+b,y\in PT\setminus \{0\}$:
- - $\vdash x > y \leftrightarrow x > y + 0$
- 若 $x\in PT\setminus \{0\},y=c+d$:
- - $\vdash x > y \leftrightarrow x + 0 > y$
- 若 $x=\varphi_a(b),y=\varphi_c(d)$:
- - 若 $a=c$:
- - - $\vdash x > y \leftrightarrow b > d$
- - 若 $a>c$:
- - - $\vdash x > y \leftrightarrow x > d$
- - 若 $a<c$:
- - - $\vdash x > y \leftrightarrow b > y$
  
6.以此定义 $ <,\le,\ge,=$


7.$OT\subset T$
- $0\in OT$
- $(a,b)\in OT^2\land \varphi_a(b) > b \Rightarrow \varphi_a(b)\in OT$
- $a\in OT\Rightarrow \varphi_a(0)\in OT$
- $(a,b)\in (OT\cap PT\setminus \{0\})\times OT\setminus \{0\}\land a\ge b\Rightarrow a+b\in OT$
### 1.2 有限维元版本
1.$T$:
- $0\in T$
- $(a,b)\in PT\times T\Rightarrow a+b\in T$
- $(a_i)_{i\in L\in \mathbb{N}}\in T^{L+1}\land \lnot\exists i\in L(\forall j \in [i,L](a_j=0))\Rightarrow \varphi(a_{L},...,a_0)\in T$
  
2.$PT\subset T$:
- $0\in PT$
- $(a_i)_{i\in L\in \mathbb{N}}\in T^{L+1}\land \lnot\exists i\in L(\forall j \in [i,L](a_j=0))\Rightarrow \varphi(a_L,...,a_0)\in PT$  
  
3.辅助记号:
3.1 $\text{toseq}(A):T^n\to T$：
- 若 $A=(a_0,...,a_{n-1})$:
- - $\text{toseq}(A)=\varphi(a_0,...,a_{n-1})$
3.2 $A\oplus B:T^n\times T^m\to T^{n+m}$
- - 若 $A=(a_0,...,a_{n-1}),B=(b_0,...,b_{m-1})$:
- - $A\oplus B=(a_0,...,a_{n-1},b_0,...,b_{m-1})$
3.3 $\text{SeqLast}(A):T^n\to T$：
- 若 $A=(a_0,...,a_{n-1})$:
- - $\text{SeqLast}(A)=a_{n-1}$
3.4 $\text{SeqLength}(A):T^n\to T$：
- 若 $A=(a_0,...,a_{n-1})$:
- - $\text{SeqLength}(A)=n$


4.对于$x[n]:T\cdot On\to T$:
- 若$n>\text{cof}(x)$:
- - $x[n]=x[\text{cof}(x)]$
- 若$n=\text{cof}(x)$
- - $x[n]=x$
- 若$x=0$:
- - $x[n]=0,\text{cof}(x)=0$
- 若 $x=a+b$: 
- -  $x[n]=a+b[n],\text{cof}(x)=\text{cof}(b)$
- 若 $x=\varphi(a)$:
- - 若$a=0$:
- - - $x[n]=n,\text{cof}(x)=1$,记$1=\varphi(0)$
- - 若$a=a'+1$,即$\text{cof}(a)=1$:
- - - $x[0]=\varphi(a'),x[n+1]=x[n]+\varphi(a'),\text{cof}(x)=\omega$
- - 若$\text{cof}(a)\ge\omega$:
- - - $x[n]=\varphi_{a[n]}(0),\text{cof}(x)=\text{cof}(a)$
- 若 $x=\text{toseq}(A),A=t\opuls (s)\oplus o \oplus (a) ,,\exists n@\mathbb{N}(o=(0)_{i@n})$:
- - 若 $s=s'+1$
- - - 若 $a=0$:
- - - - $x[0]=\text{toseq}(t\opuls (s')\oplus o \oplus (a)),x[n+1]=\text{toseq}(t\opuls (s')\oplus (x[n])\oplus o ),\text{cof}(x)=\omega$
- - - 若 $a=a'+1$:
- - - - $x[0]=\text{toseq}(t\opuls (s')\oplus o \oplus (a'))+1,x[n+1]=\text{toseq}(t\opuls (s')\oplus (x[n])\oplus o ),\text{cof}(x)=\omega$
- - - 若 $\text{cof}(a)\ge\omega$:
- - - - $x[n]=\text{toseq}(t\opuls (s')\oplus o \oplus (a[n])),\text{cof}(x)=\text{cof}(a)$
- - 若 $\text{cof}(s)\ge\omega$:
- - - $x[n]=\text{toseq}(t\opuls (s[n])\oplus o \oplus (a[n])),\text{cof}(x)=\text{cof}(s)$
  
5.对于$\mathcal{o}(x):T\to On$:
- 若 $x=0$:
- - $\mathcal{o}(x)=0$
- 若 $x=x'+1$,即$\text{cof}(x)=1$:
- - $\mathcal{o}(x)=\mathcal{o}(x')+1$
- 若 $\text{cof}(x)\ge\omega$:
- - $\mathcal{o}(x)[n]=\mathcal{o}(x[n]),\text{cf}(\mathcal{o}(x))=\text{cof}(x),\mathcal{o}(x)=sup\{\mathcal{o}(x)[n]\mid n < cf(\mathcal{o}(x))\}$
  
6.对于命题$x,y\in PT,x\triangleright y$：
- 若 $x=0$:
- - $\nvdash x\triangleright y$
- 若 $y=0,x\neq 0$:
- - $\vdash x\triangleright y$
- 若 $x=\varphi(x_{L_x},...,x_0),y=\varphi(y_{L_y},...,y_0)$:
- - 若$L_x>L_y$:
- - - $\vdash x\triangleright y$
- - 若$L_x=L_y$:
- - - 若$x_{L_x}> y_{L_y}$:
- - - - $\vdash x\triangleright y$
- - - 若$x_{L_x}= y_{L_y}$:
- - - - $\vdash x\triangleright y \leftrightarrow \exists i (\forall j\in L_x\setminus i(x_j=y_j)\land x_i>y_i)$

7.对于命题$x,y\in T,x> y$：
- 若 $x=0$:
- - $\nvdash x> y$
- 若 $y=0\land x\ne 0$:
- - $\vdash x> y$
- 若 $x = a + b,y = c + d$:
- - 若 $a > c$
- - - $\vdash x > y$
- - 若 $a = c$
- - - $\vdash x > y \leftrightarrow b > d$
- 若 $x=a+b,y\in PT\setminus \{0\}$:
- - $\vdash x > y \leftrightarrow x > y + 0$
- 若 $x\in PT\setminus \{0\},y=c+d$:
- - $\vdash x > y \leftrightarrow x + 0 > y$
- 若 $x=\varphi(a_{L_1},...,a_0),y=\varphi(b_{L_2},...,b_0)$:
- - 若 $L_1=L_2=L=0$:
- - - $\vdash a_0>b_0 \rightarrow x> y$
- - 若 $L_1=L_2=L \forall i \in [L,0)(a_i=b_i) $:
- - - $\vdash a_0>b_0 \rightarrow x> y$
- - else:
- - - 若 $x\triangleright y$:
- - - - 令 $f(h)=\varphi(\underbrace{b_{L_2},...,b_i,h,0...,}_{L_2})\land \lnot \exists n\in i (\forall j \in [L_2,i] (b_j<x)),x \triangleright f(0)$
- - - - $\vdash x> y \leftrightarrow f(x)> y $
- - - 若 $y\triangleright x$:
- - - - 令 $f(h)=\varphi(\underbrace{a_{L_1},...,a_i,h,0...,}_{L_1})\land \lnot \exists n\in i (\forall j \in [L_1,i] (a_j<y)),y \triangleright f(0)$
- - - - $\vdash x> y \leftrightarrow x>f(y) $

8.以此定义 $ <,\le,\ge,=$


9.$OT\subset T$
- $0\in OT$
- $L\in \mathbb{N},(a_i)_{i\in L}\in OT^L\land \forall i \in L(\varphi(a_{L-1},...,a_0)>a_i) \land \lnot\exists i\in L\forall j\in [i,L)(a_j=0) \Rightarrow \varphi(a_{L-1},...,a_0)\in OT$
- $a\in OT\Rightarrow \varphi_a(0)\in OT$
- $(a,b)\in (OT\cap PT\setminus \{0\})\times OT\setminus \{0\}\land a\ge b\Rightarrow a+b\in OT$