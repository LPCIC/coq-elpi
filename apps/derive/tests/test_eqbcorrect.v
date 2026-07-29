From elpi.apps Require Import derive.eqbcorrect.
From elpi.apps.derive Require Import param1. (* FIXME, the clause is in param1 *)
From elpi.apps.derive.tests Require Import test_derive_corelib test_eqType_ast test_tag test_fields test_eqb test_induction 
                                           test_param1 test_param1_trivial test_param1_functor.
Import test_derive_corelib.Coverage 
       test_eqType_ast.Coverage 
       test_tag.Coverage 
       test_fields.Coverage
       test_eqb.Coverage 
       test_induction.Coverage 
       test_param1.Coverage 
       test_param1_trivial.Coverage 
       test_param1_functor.Coverage.
    
Module Coverage.

(* Elpi Trace (* "derive.eqbcorrect.*" "derive.param1.functor.*" "correct-lemma-for" *) "param1-functor-for". *)
Elpi derive.eqbcorrect empty. 
Elpi derive.eqbcorrect unit. 
Elpi derive.eqbcorrect peano.
Elpi derive.eqbcorrect option.
Elpi derive.eqbcorrect pair.
Elpi derive.eqbcorrect seq.
Elpi derive.eqbcorrect box_peano.
Elpi derive.eqbcorrect rose.
Elpi derive.eqbcorrect rose_p.
Elpi derive.eqbcorrect rose_o.
Fail Elpi derive.eqbcorrect nest. (* Maybe fixable *)
Fail Elpi derive.eqbcorrect w.    (* Not fixable *)
Fail Elpi derive.eqbcorrect vect. (* Can be done *)
Fail Elpi derive.eqbcorrect dyn.  (* Not Fixable *)
Fail Elpi derive.eqbcorrect zeta. (* FIXME *)
Elpi derive.eqbcorrect beta.
Fail Elpi derive.eqbcorrect iota.
(*
Elpi derive.eqbcorrect large.
*)
Elpi derive.eqbcorrect prim_int.
Fail Elpi derive.eqbcorrect prim_float. (* Can not work, we don't have a syntaxtic test *)
Elpi derive.eqbcorrect prim_string.
Elpi derive.eqbcorrect fo_record.
Elpi derive.eqbcorrect pa_record.
Elpi derive.eqbcorrect pr_record.   
Fail Elpi derive.eqbcorrect dep_record.
Elpi derive.eqbcorrect enum.
Fail Elpi derive.eqbcorrect eq.
Elpi derive.eqbcorrect bool.
Elpi derive.eqbcorrect sigma_bool.
Elpi derive.eqbcorrect sigma_bool2.
Elpi derive.eqbcorrect ord.
Elpi derive.eqbcorrect ord2.
Elpi derive.eqbcorrect val.
Elpi derive.eqbcorrect alias.
Elpi derive.eqbcorrect mempty.
Elpi derive.eqbcorrect munit.
Elpi derive.eqbcorrect mpeano.
Elpi derive.eqbcorrect moption.
Elpi derive.eqbcorrect mtree.


End Coverage.

Import Coverage.

Redirect "tmp" Check peano_eqb_correct : forall n m, peano_eqb n m = true -> n = m.
Redirect "tmp" Check peano_eqb_refl : forall n, peano_eqb n n = true.

Redirect "tmp" Check ord_eqb_correct : forall n, eqb_correct (ord_eqb n n).
Redirect "tmp" Check ord_eqb_refl : forall n, eqb_reflexive (ord_eqb n n).

Redirect "tmp" Check ord2_eqb_correct : forall n, eqb_correct (ord2_eqb n n).
Redirect "tmp" Check ord2_eqb_refl : forall n, eqb_reflexive (ord2_eqb n n).

Redirect "tmp" Check val_eqb_correct : eqb_correct val_eqb.
Redirect "tmp" Check val_eqb_refl : eqb_reflexive val_eqb.

Redirect "tmp" Check alias_eqb_correct : eqb_correct alias_eqb.
Redirect "tmp" Check alias_eqb_refl : eqb_reflexive alias_eqb.

Module EqbCorrectStandaloneFirst.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.eqType.ast tree.
  Elpi derive.tag tree.
  Elpi derive.fields tree.
  Elpi derive.param1 tree.
  Elpi derive.param1.functor is_tree.
  Elpi derive.induction tree.
  Elpi derive.param1.inhab is_tree.
  Elpi derive.eqb tree.
  Elpi derive.eqbcorrect tree.

  Redirect "tmp" Check tree_eqb_correct : eqb_correct tree_eqb.
  Redirect "tmp" Check tree_eqb_refl : eqb_reflexive tree_eqb.
  Redirect "tmp" Check forest_eqb_correct : eqb_correct forest_eqb.
  Redirect "tmp" Check forest_eqb_refl : eqb_reflexive forest_eqb.
  Redirect "tmp" Elpi Query derive.eqbcorrect lp:{{
    eqcorrect-for {{:gref tree}} _ _,
    eqcorrect-for {{:gref forest}} _ _
  }}.
End EqbCorrectStandaloneFirst.

Module EqbCorrectStandaloneSecond.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.eqType.ast tree.
  Elpi derive.tag tree.
  Elpi derive.fields tree.
  Elpi derive.param1 tree.
  Elpi derive.param1.functor is_tree.
  Elpi derive.induction tree.
  Elpi derive.param1.inhab is_tree.
  Elpi derive.eqb tree.
  Elpi derive.eqbcorrect forest.

  Redirect "tmp" Check tree_eqb_correct : eqb_correct tree_eqb.
  Redirect "tmp" Check tree_eqb_refl : eqb_reflexive tree_eqb.
  Redirect "tmp" Check forest_eqb_correct : eqb_correct forest_eqb.
  Redirect "tmp" Check forest_eqb_refl : eqb_reflexive forest_eqb.
End EqbCorrectStandaloneSecond.

Module EqbCorrectParametrizedNested.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  Elpi derive.eqType.ast ptree.
  Elpi derive.tag ptree.
  Elpi derive.fields ptree.
  Elpi derive.param1 ptree.
  Elpi derive.param1.functor is_ptree.
  Elpi derive.induction ptree.
  Elpi derive.param1.inhab is_ptree.
  Elpi derive.eqb ptree.
  Elpi derive.eqbcorrect ptree.

  Redirect "tmp" Check ptree_eqb_correct : forall A eqA, eqb_correct eqA -> forall x, eqb_correct_on (ptree_eqb A eqA) x.
  Redirect "tmp" Check ptree_eqb_refl : forall A eqA, eqb_reflexive eqA -> forall x, eqb_refl_on (ptree_eqb A eqA) x.
  Redirect "tmp" Check pforest_eqb_correct : forall A eqA, eqb_correct eqA -> forall x, eqb_correct_on (pforest_eqb A eqA) x.
  Redirect "tmp" Check pforest_eqb_refl : forall A eqA, eqb_reflexive eqA -> forall x, eqb_refl_on (pforest_eqb A eqA) x.
  Redirect "tmp" Check ptree_eqb_correct_aux : forall A eqA x, is_ptree A (eqb_correct_on eqA) x -> eqb_correct_on (ptree_eqb A eqA) x.
  Redirect "tmp" Check ptree_eqb_refl_aux : forall A eqA x, is_ptree A (eqb_refl_on eqA) x -> eqb_refl_on (ptree_eqb A eqA) x.
  Redirect "tmp" Check pforest_eqb_correct_aux : forall A eqA x, is_pforest A (eqb_correct_on eqA) x -> eqb_correct_on (pforest_eqb A eqA) x.
  Redirect "tmp" Check pforest_eqb_refl_aux : forall A eqA x, is_pforest A (eqb_refl_on eqA) x -> eqb_refl_on (pforest_eqb A eqA) x.

  (* the _aux lemmas are used for the parametrized mutual inductives nested here *)
  Inductive wrap := W (t : ptree peano) (f : pforest peano).

  Elpi derive.eqType.ast wrap.
  Elpi derive.tag wrap.
  Elpi derive.fields wrap.
  Elpi derive.param1 wrap.
  Elpi derive.param1.functor is_wrap.
  Elpi derive.induction wrap.
  Elpi derive.param1.inhab is_wrap.
  Elpi derive.eqb wrap.
  Elpi derive.eqbcorrect wrap.

  Redirect "tmp" Check wrap_eqb_correct : eqb_correct wrap_eqb.
  Redirect "tmp" Check wrap_eqb_refl : eqb_reflexive wrap_eqb.
End EqbCorrectParametrizedNested.
