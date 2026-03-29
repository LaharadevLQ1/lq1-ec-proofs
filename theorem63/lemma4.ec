require import AllCore Real RealExp IntDiv.
require import StdOrder.
import RealOrder.

lemma half_pow_bound (k : int) :
  0 < k =>
  (1%r / 2%r) ^ (k%r) <= 1%r / 2%r.
proof. admit. qed.
lemma div_helper (n : int) :
  3 < n =>
  2 * n %/ 3 <= 2 * (2 * n %/ 3 - n %/ 3).
proof. move => hn. smt(). qed.

lemma forged_ge_half (n corrupt quorum : int) :
  3 < n =>
  quorum = 2 * n %/ 3 =>
  corrupt < n %/ 3 =>
  1%r / 2%r <= (quorum - corrupt)%r / quorum%r.
proof.
  move => hn hq hcorr.
  have hq1 : 0 < quorum by smt().
  have hq1r : 0%r < quorum%r by smt(lt_fromint).
  have hineq : quorum <= 2 * (quorum - corrupt).
  + have h := div_helper n hn. smt().
  have hreal : quorum%r <= 2%r * (quorum - corrupt)%r.
  + smt(le_fromint fromintM fromintB).
  rewrite ler_pdivl_mulr //.
  smt().
qed.

lemma bft_soundness (n corrupt quorum k : int) :
  3 < n =>
  0 <= corrupt =>
  quorum = 2 * n %/ 3 =>
  corrupt < n %/ 3 =>
  0 < k =>  (1%r - (quorum - corrupt)%r / quorum%r) ^ (k%r)
    <= (1%r / 2%r) ^ (k%r).
proof.
  move => hn hcpos hq hcorr hk.
  have hfrac := forged_ge_half n corrupt quorum hn hq hcorr.
  have hq1 : 0 < quorum by smt().
  have hq1r : 0%r < quorum%r by smt(lt_fromint).
  have hle1 : (quorum - corrupt)%r / quorum%r <= 1%r.
  + rewrite ler_pdivr_mulr //.
  smt(le_fromint fromintB).
  have hbase : 0%r <= 1%r - (quorum - corrupt)%r / quorum%r by smt().
  have hbound : 1%r - (quorum - corrupt)%r / quorum%r <= 1%r / 2%r by smt().
have hkr : 0%r <= k%r by smt(le_fromint).
  apply rpow_hmono.
  + exact hkr.
  + split.
  + smt().
    + smt().
qed.
