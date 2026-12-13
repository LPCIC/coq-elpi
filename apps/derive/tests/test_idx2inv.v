From elpi.apps Require Import derive.param1 derive.invert derive.induction derive.idx2inv.
From elpi.apps.derive.tests Require Import test_derive_corelib test_invert.

Elpi derive.param1 list.
Elpi derive.invert is_list.
Elpi derive.idx2inv is_list.

Redirect "tmp" Check is_list_to_is_list_inv :
  forall A PA l, is_list A PA l -> is_list_inv A PA l.

Module Coverage.
Import test_derive_corelib.Coverage.
Import test_invert.Coverage.

Elpi derive.idx2inv empty.
Fail Elpi derive.idx2inv mempty.
Elpi derive.idx2inv unit.
Fail Elpi derive.idx2inv munit.
Fail Elpi derive.idx2inv peano.
Fail Elpi derive.idx2inv mpeano.
Elpi derive.idx2inv option.
Fail Elpi derive.idx2inv moption.
Elpi derive.idx2inv pair.
Fail Elpi derive.idx2inv seq.
Elpi derive.idx2inv box_peano.
Fail Elpi derive.idx2inv rose.
Fail Elpi derive.idx2inv rose_p.
Elpi derive.idx2inv rose_o.
Fail Elpi derive.idx2inv mtree.
Fail Elpi derive.idx2inv nest.
Fail Elpi derive.idx2inv w.
Fail Elpi derive.idx2inv vect.
Elpi derive.idx2inv dyn.
Fail Elpi derive.idx2inv zeta.
Elpi derive.idx2inv beta.
Elpi derive.idx2inv iota.
Elpi derive.idx2inv large.
Elpi derive.idx2inv prim_int.
Elpi derive.idx2inv prim_float.
Elpi derive.idx2inv prim_string.
Fail Elpi derive.idx2inv fo_record.
Fail Elpi derive.idx2inv pa_record.
Fail Elpi derive.idx2inv pr_record.
Fail Elpi derive.idx2inv dep_record.
Elpi derive.idx2inv enum.
Fail Elpi derive.idx2inv sigma_bool.
Fail Elpi derive.idx2inv sigma_bool2.
Elpi derive.idx2inv ord.
Elpi derive.idx2inv ord2.
Elpi derive.idx2inv val.
End Coverage.
