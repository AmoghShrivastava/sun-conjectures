Telescoping certificates for "Proof of Z.-W. Sun's type X series for 1/pi"
===========================================================================

Four plain-text files, one per identity:

  cert_A_G.txt    curve A, identity (T_A)   third-order telescoper   (Proposition 3.3)
  cert_A_sat.txt  curve A, identity (S_A)   second-order telescoper  (Proposition 3.4)
  cert_B_G.txt    curve B, identity (T_B)   third-order telescoper   (Proposition 3.3)
  cert_B_sat.txt  curve B, identity (S_B)   second-order telescoper  (Proposition 3.4)

Format of each file (expressions in Python/SymPy syntax, ** = power; variables k and p):

  line 1        a header
  next lines    the telescoper coefficients b_0, b_1, ..., b_r in Q(p), one per line, the last one being 1
                (r = 3 for *_G, r = 2 for *_sat)
  blank line
  a header
  4 lines       the four entries of the certificate row vector c(k,p), polynomial of degree 3 in k with
                coefficients in Q(p)

Here p is the parameter of the curve (p = epsilon on curve A, p = X on curve B).

Meaning (notation of Section 3 of the paper).  With
  e_k = C(2k,k) z^k ( P_k(x) P_2k(y),  P_{k+1}(x) P_2k(y),  P_k(x) y P_{2k+1}(y),  P_{k+1}(x) y P_{2k+1}(y) )^T
on the curve (x, Y = y^2, z)(p), the shift matrix S(k,p) (e_{k+1} = S e_k) and the derivative matrix M(k,p)
(d/dp e_k = M e_k) of Lemma 3.1, and row vectors l_0, l_{j+1} = d/dp l_j + l_j M, the certificate identity is

      sum_{j=0}^{r} b_j(p) l_j(k,p)  =  c(k+1,p) S(k,p) - c(k,p)          in Q(k,p)^4,

where l_0 = (1,0,0,0) for *_G and
      l_0 = (c0 - c1*p*omega - c2*k) (1,0,0,0) + c1*p * (first row of M),   omega = A2'/(2 A2),
for *_sat, with c0, c1, c2 as in Theorems 2.3 / 2.4 and A2 = 1+4p^2 (curve A), A2 = Q/(1-4p) (curve B).

The identity is verified symbolically by ../verify/verify_certificates.py, which also checks the side
conditions (c(0,p).e_0 = 0, pole orders at p = 0, local exponents, initial terms).  The files can be checked
in any other computer algebra system.
