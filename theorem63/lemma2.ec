require import AllCore Real IntDiv.
require import StdOrder.
import RealOrder.

lemma div_helper (n : int) :
  3 < n =>
  2 * n %/ 3 <= 2 * (2 * n %/ 3 - n %/ 3).
proof.
  move => hn. smt().
qed.

lemma forged_fraction_half (n corrupt quorum : int) :
  3 < n =>
  quorum = 2 * n %/ 3 =>
  corrupt < n %/ 3 =>
  quorum <= 2 * (quorum - corrupt).
proof.
  move => hn hq hcorr.
  have h := div_helper n hn.
  smt().
qed.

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
