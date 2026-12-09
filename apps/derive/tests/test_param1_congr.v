From elpi.apps Require Import derive derive.param1_congr.

From elpi.apps Require Import test_derive_corelib test_param1.
Import test_derive_corelib.Coverage.
Import test_param1.Coverage.


Module Coverage.

Elpi derive.param1.congr is_empty.
Elpi derive.param1.congr is_unit.
Elpi derive.param1.congr is_peano.
Elpi derive.param1.congr is_option.
Elpi derive.param1.congr is_pair.
Elpi derive.param1.congr is_seq.
Elpi derive.param1.congr is_box_peano.
Elpi derive.param1.congr is_nest.
Elpi derive.param1.congr is_rose.
Elpi derive.param1.congr is_rose_p.
Elpi derive.param1.congr is_rose_o.
Elpi derive.param1.congr is_w.
Elpi derive.param1.congr is_vect.
Elpi derive.param1.congr is_dyn.
Elpi derive.param1.congr is_zeta.
Elpi derive.param1.congr is_beta.
Elpi derive.param1.congr is_iota.
(*
Elpi derive.param1.congr is_large. (* slow *)
*)
Elpi derive.param1.congr is_prim_int.
Elpi derive.param1.congr is_prim_float.
Elpi derive.param1.congr is_prim_string.
Elpi derive.param1.congr is_fo_record.
Elpi derive.param1.congr is_pa_record.
Elpi derive.param1.congr is_pr_record.
Elpi derive.param1.congr is_dep_record.
Elpi derive.param1.congr is_enum.
Elpi derive.param1.congr is_bool.
Elpi derive.param1.congr is_eq.
Elpi derive.param1.congr is_sigma_bool.
Elpi derive.param1.congr is_sigma_bool2.
Elpi derive.param1.congr is_ord.
Elpi derive.param1.congr is_val.
Elpi derive.param1.congr is_mempty.
Elpi derive.param1.congr is_munit.
Elpi derive.param1.congr is_mpeano.
Elpi derive.param1.congr is_moption.
Elpi derive.param1.congr is_mtree.

End Coverage.

Import Coverage.

Redirect "tmp" Check congr_is_tt : is_tt = is_tt.

Redirect "tmp" Check congr_is_Zero : is_Zero = is_Zero.
Redirect "tmp" Check congr_is_Succ : forall x p1 p2, p1 = p2 -> is_Succ x p1 = is_Succ x p2.

Redirect "tmp" Check congr_is_None : forall A PA, is_None A PA = is_None A PA.
Redirect "tmp" Check congr_is_Some : forall A PA x p1 p2, p1 = p2 -> is_Some A PA x p1 = is_Some A PA x p2.

Redirect "tmp" Check congr_is_Comma : forall A PA B PB x p1 p2, p1 = p2 -> forall y q1 q2, q1 = q2 -> is_Comma A PA B PB x p1 y q1 = is_Comma A PA B PB x p2 y q2.

Redirect "tmp" Check congr_is_Nil : forall A PA, is_Nil A PA = is_Nil A PA.
Redirect "tmp" Check congr_is_Cons : forall A PA x p1 p2, p1 = p2 -> forall y q1 q2, q1 = q2 -> is_Cons A PA x p1 y q1 = is_Cons A PA x p2 y q2.

Redirect "tmp" Check congr_is_Leaf : forall A PA x p1 p2, p1 = p2 -> is_Leaf A PA x p1 = is_Leaf A PA x p2.
Redirect "tmp" Check congr_is_Node : forall A PA x p1 p2, p1 = p2 -> is_Node A PA x p1 = is_Node A PA x p2.

Fail Check congr_is_NilN.
Fail Check congr_is_ConsN.

Redirect "tmp" Check congr_is_via : forall A PA x p1 p2, p1 = p2 -> is_via A PA x p1 = is_via A PA x p2.

Redirect "tmp" Check congr_is_VNil : forall A PA, is_VNil A PA = is_VNil A PA.
Fail Check congr_is_VCons.

Fail Check congr_is_box.

Redirect "tmp" Check congr_is_Envelope : forall A PA x p1 p2, p1 = p2 -> forall y q1 q2, q1 = q2 -> is_Envelope A PA x p1 y q1 = is_Envelope A PA x p2 y q2. 

Redirect "tmp" Check congr_is_Redex : forall A PA x p1 p2, p1 = p2 -> is_Redex A PA x p1 = is_Redex A PA x p2.

Fail Check congr_is_Why.

(* Check congr_is_K1 . *)

Redirect "tmp" Check congr_is_PI : forall (x : PrimInt63.int) (p1 p2 : is_uint63 x), p1 = p2 -> is_PI x p1 = is_PI x p2.
Redirect "tmp" Check congr_is_PF : forall (x : PrimFloat.float) (p1 p2 : is_float64 x), p1 = p2 -> is_PF x p1 = is_PF x p2.

Redirect "tmp" Check congr_is_Build_fo_record : forall n p1 p2, p1 = p2 -> forall b q1 q2, q1 = q2 -> is_Build_fo_record n p1 b q1= is_Build_fo_record n p2 b q2.
Redirect "tmp" Check congr_is_Build_pa_record : forall A PA n p1 p2, p1 = p2 -> forall b q1 q2, q1 = q2 -> is_Build_pa_record A PA n p1 b q1= is_Build_pa_record A PA n p2 b q2.
Redirect "tmp" Check congr_is_Build_pr_record : forall A pr n p1 p2, p1 = p2 -> forall b q1 q2, q1 = q2 -> is_Build_pr_record A pr n p1 b q1= is_Build_pr_record A pr n p2 b q2.
Redirect "tmp" Check congr_is_E1 : is_E1 = is_E1.

Module MutualStandaloneFirst.
  From elpi.apps Require Import derive.param1_congr.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.congr is_tree.

  Redirect "tmp" Check congr_is_node : forall (x : forest) (p1 p2 : is_forest x), p1 = p2 -> is_node x p1 = is_node x p2.
  Redirect "tmp" Check congr_is_empty : is_empty = is_empty.
  Redirect "tmp" Check congr_is_cons : forall (x : tree) (p1 p2 : is_tree x), p1 = p2 -> forall (x0 : forest) (p3 p4 : is_forest x0), p3 = p4 -> is_cons x p1 x0 p3 = is_cons x p2 x0 p4.
End MutualStandaloneFirst.

Module MutualStandaloneSecond.
  From elpi.apps Require Import derive.param1_congr.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.congr is_forest.

  Redirect "tmp" Check congr_is_node : forall (x : forest) (p1 p2 : is_forest x), p1 = p2 -> is_node x p1 = is_node x p2.
  Redirect "tmp" Check congr_is_empty : is_empty = is_empty.
  Redirect "tmp" Check congr_is_cons : forall (x : tree) (p1 p2 : is_tree x), p1 = p2 -> forall (x0 : forest) (p3 p4 : is_forest x0), p3 = p4 -> is_cons x p1 x0 p3 = is_cons x p2 x0 p4.
End MutualStandaloneSecond.

Module MutualMetaFirst.
  From elpi.apps Require Import derive.param1_congr.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_congr)] derive tree.

  Redirect "tmp" Check congr_is_node : forall (x : forest) (p1 p2 : is_forest x), p1 = p2 -> is_node x p1 = is_node x p2.
  Redirect "tmp" Check congr_is_empty : is_empty = is_empty.
  Redirect "tmp" Check congr_is_cons : forall (x : tree) (p1 p2 : is_tree x), p1 = p2 -> forall (x0 : forest) (p3 p4 : is_forest x0), p3 = p4 -> is_cons x p1 x0 p3 = is_cons x p2 x0 p4.
End MutualMetaFirst.

Module MutualMetaSecond.
  From elpi.apps Require Import derive.param1_congr.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_congr)] derive forest.

  Redirect "tmp" Check congr_is_node : forall (x : forest) (p1 p2 : is_forest x), p1 = p2 -> is_node x p1 = is_node x p2.
  Redirect "tmp" Check congr_is_empty : is_empty = is_empty.
  Redirect "tmp" Check congr_is_cons : forall (x : tree) (p1 p2 : is_tree x), p1 = p2 -> forall (x0 : forest) (p3 p4 : is_forest x0), p3 = p4 -> is_cons x p1 x0 p3 = is_cons x p2 x0 p4.
End MutualMetaSecond.

Module ParametrizedMutual.
  From elpi.apps Require Import derive.param1_congr.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1,param1_congr)] derive ptree.

  Redirect "tmp" Check congr_is_pnode : forall (x : Type) (p : x -> Type) (x0 : x) (p1 p2 : p x0), p1 = p2 -> forall (x1 : pforest x) (p3 p4 : is_pforest x p x1), p3 = p4 -> is_pnode x p x0 p1 x1 p3 = is_pnode x p x0 p2 x1 p4.
  Redirect "tmp" Check congr_is_pempty : forall (x : Type) (p : x -> Type), is_pempty x p = is_pempty x p.
  Redirect "tmp" Check congr_is_pcons : forall (x : Type) (p : x -> Type) (x0 : ptree x) (p1 p2 : is_ptree x p x0), p1 = p2 -> forall (x1 : pforest x) (p3 p4 : is_pforest x p x1), p3 = p4 -> is_pcons x p x0 p1 x1 p3 = is_pcons x p x0 p2 x1 p4.
End ParametrizedMutual.
