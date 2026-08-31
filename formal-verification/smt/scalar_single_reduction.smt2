; A 256-bit input to Scalar::from_bytes_reduced needs at most one subtraction
; of the P-256 group order.  If x >= N, this asks whether x - N can still be
; >= N.  Unsatisfiable means the source's single conditional subtraction is
; sufficient over the complete input domain.
(set-logic QF_BV)

(define-fun N () (_ BitVec 256)
  #xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551)
(declare-fun x () (_ BitVec 256))

(assert (bvuge x N))
(assert (bvuge (bvsub x N) N))
(check-sat)
