require import AllCore Real RealExp.

lemma half_pow_bound (k : int) :
  0 < k =>
  (1%r / 2%r) ^ (k%r) <= 1%r / 2%r.
proof.
  move => hk.
  have h1 : 0%r < 1%r / 2%r by smt().
  have hln : ln (1%r / 2%r) < 0%r by smt(ln1 lnV ln_gt0).
  have hlt : (1%r/2%r)^(k%r) < 1%r/2%r.
  + rewrite !rpowE //.
    apply exp_mono_ltr.
    apply ltr_pmul2r => //.
    smt(le_fromint).
  smt().
qed.
