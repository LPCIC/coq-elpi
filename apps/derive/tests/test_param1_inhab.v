From elpi.apps Require Import derive derive.param1_trivial.

From elpi.apps Require Import test_derive_corelib test_param1.
Import test_derive_corelib.Coverage.
Import test_param1.Coverage.

Module Coverage.
Elpi derive.param1.inhab is_empty.
Elpi derive.param1.inhab is_unit.
Elpi derive.param1.inhab is_peano.
Elpi derive.param1.inhab is_option.
Elpi derive.param1.inhab is_pair.
Elpi derive.param1.inhab is_seq.
Elpi derive.param1.inhab is_box_peano.
Fail Elpi derive.param1.inhab is_nest.
Elpi derive.param1.inhab is_rose.
Elpi derive.param1.inhab is_rose_p.
Elpi derive.param1.inhab is_rose_o.
Elpi derive.param1.inhab is_w.
Fail Elpi derive.param1.inhab is_vect.
Fail Elpi derive.param1.inhab is_dyn.
Elpi derive.param1.inhab is_zeta.
Elpi derive.param1.inhab is_beta.
Fail Elpi derive.param1.inhab is_iota.
Elpi derive.param1.inhab is_large.
Elpi derive.param1.inhab is_prim_int.
Elpi derive.param1.inhab is_prim_float.
Elpi derive.param1.inhab is_prim_string.
Elpi derive.param1.inhab is_fo_record.
Elpi derive.param1.inhab is_pa_record.
Elpi derive.param1.inhab is_pr_record.
Fail Elpi derive.param1.inhab is_dep_record.
Elpi derive.param1.inhab is_enum.
Fail Elpi derive.param1.inhab is_sigma_bool.
Fail Elpi derive.param1.inhab is_sigma_bool2.
Fail Elpi derive.param1.inhab is_ord.
Fail Elpi derive.param1.inhab is_ord2.
Fail Elpi derive.param1.inhab is_val.
Elpi derive.param1.inhab is_alias.
Elpi derive.param1.inhab is_mempty.
Elpi derive.param1.inhab is_munit.
Elpi derive.param1.inhab is_mpeano.
Elpi derive.param1.inhab is_moption.
Elpi derive.param1.inhab is_mtree.
End Coverage.
