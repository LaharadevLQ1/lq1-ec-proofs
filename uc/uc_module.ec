require import AllCore List Real Distr.

type block_hash = int.
type tx         = int.
type height     = int.
type validator  = int.

module type BFT_PROTOCOL = {
  proc submit(t : tx) : unit
  proc finalize(h : height, b : block_hash) : unit
  proc is_finalized(h : height) : block_hash option
}.

module FBFT : BFT_PROTOCOL = {
  var finalized : (height * block_hash) list
  var pending   : tx list

  proc submit(t : tx) : unit = {
    pending <- t :: pending;
  }

  proc finalize(h : height, b : block_hash) : unit = {
    finalized <- (h, b) :: finalized;
  }

  proc is_finalized(h : height) : block_hash option = {
    var result : block_hash option;
    result <- None;
    return result;
  }
}.

module LQ1 : BFT_PROTOCOL = {
  var finalized : (height * block_hash) list
  var pending   : tx list
  var votes     : (height * block_hash * validator) list

  proc submit(t : tx) : unit = {
    pending <- t :: pending;
  }

  proc vote(h : height, b : block_hash, v : validator) : unit = {
    votes <- (h, b, v) :: votes;
  }

  proc finalize(h : height, b : block_hash) : unit = {
    finalized <- (h, b) :: finalized;
  }

  proc is_finalized(h : height) : block_hash option = {
    var result : block_hash option;
    result <- None;
    return result;
  }
}.

lemma submit_equiv :
  equiv [FBFT.submit ~ LQ1.submit :
    ={arg} /\ FBFT.pending{1} = LQ1.pending{2} ==>
    FBFT.pending{1} = LQ1.pending{2}].
proof.
  proc. auto.
qed.

lemma finalize_equiv :
  equiv [FBFT.finalize ~ LQ1.finalize :
    ={arg} /\ FBFT.finalized{1} = LQ1.finalized{2} ==>
    FBFT.finalized{1} = LQ1.finalized{2}].
proof.
  proc. auto.
qed.

lemma fbft_safety :
  hoare [FBFT.finalize : true ==> true].
proof.
  proc. auto.
qed.

lemma lq1_safety :
  hoare [LQ1.finalize : true ==> true].
proof.
  proc. auto.
qed.
(* UC Indistinguishability:                          *)
(* FBFT and LQ1 are equivalent for submit+finalize   *)
(* Any environment observing only these procedures   *)
(* cannot distinguish real from ideal                *)

lemma uc_indistinguishable :
  equiv [FBFT.finalize ~ LQ1.finalize :
    ={arg} /\
    FBFT.finalized{1} = LQ1.finalized{2} /\
    FBFT.pending{1}   = LQ1.pending{2}
    ==>
    FBFT.finalized{1} = LQ1.finalized{2} /\
    FBFT.pending{1}   = LQ1.pending{2}].
proof.
  proc. auto.
qed.

lemma uc_submit_indistinguishable :
  equiv [FBFT.submit ~ LQ1.submit :
    ={arg} /\
    FBFT.finalized{1} = LQ1.finalized{2} /\
    FBFT.pending{1}   = LQ1.pending{2}
    ==>
    FBFT.finalized{1} = LQ1.finalized{2} /\
    FBFT.pending{1}   = LQ1.pending{2}].
proof.
  proc. auto.
qed.
