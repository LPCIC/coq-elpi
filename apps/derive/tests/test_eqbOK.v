From elpi.apps Require Import derive derive.eqbOK.

From elpi.apps.derive.tests Require Import test_derive_corelib test_eqb test_eqbcorrect.

Import test_derive_corelib.Coverage 
       test_eqType_ast.Coverage
       test_eqb.Coverage
       test_eqbcorrect.Coverage.

Module Coverage.

Elpi derive.eqbOK empty.
Elpi derive.eqbOK unit.
Elpi derive.eqbOK peano.
Elpi derive.eqbOK option.
Elpi derive.eqbOK pair.
Elpi derive.eqbOK seq.
Elpi derive.eqbOK box_peano.
Elpi derive.eqbOK rose.
Elpi derive.eqbOK rose_p.
Elpi derive.eqbOK rose_o.
Fail Elpi derive.eqbOK nest.
Fail Elpi derive.eqbOK w.
Fail Elpi derive.eqbOK vect.
Fail Elpi derive.eqbOK dyn.
Fail Elpi derive.eqbOK zeta.
Elpi derive.eqbOK beta.
Fail Elpi derive.eqbOK iota.
(*
Elpi derive.eqbOK large.
*)
Elpi derive.eqbOK prim_int.
Fail Elpi derive.eqbOK prim_float.
Elpi derive.eqbOK prim_string.
Elpi derive.eqbOK fo_record.
Elpi derive.eqbOK pa_record.
Elpi derive.eqbOK pr_record.
Fail Elpi derive.eqbOK dep_record.
Elpi derive.eqbOK enum.
Fail Elpi derive.eqbOK eq.
Elpi derive.eqbOK bool.
Elpi derive.eqbOK sigma_bool.
Elpi derive.eqbOK sigma_bool2.
Elpi derive.eqbOK ord.
Elpi derive.eqbOK ord2.
Elpi derive.eqbOK val.
Elpi derive.eqbOK alias.
Elpi derive.eqbOK mempty.
Elpi derive.eqbOK munit.
Elpi derive.eqbOK mpeano.
Elpi derive.eqbOK moption.
Elpi derive.eqbOK mtree.

End Coverage.

Import Coverage.

Redirect "tmp" Check peano_eqb_OK : forall n m, Datatypes.reflect (n = m) (peano_eqb n m).
Redirect "tmp" Check seq_eqb_OK : forall A eqA (h : forall a1 a2 : A, Datatypes.reflect (a1 = a2) (eqA a1 a2)) l1 l2, Datatypes.reflect (l1 = l2) (seq_eqb A eqA l1 l2).
Redirect "tmp" Check ord_eqb_OK : forall n (o1 o2 : ord n), Datatypes.reflect (o1 = o2) (ord_eqb n n o1 o2).
Redirect "tmp" Check alias_eqb_OK : forall x y : alias, Datatypes.reflect (x = y) (alias_eqb x y).

Module EqbOKStandaloneFirst.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect)] derive tree.
  Elpi derive.eqbOK tree.

  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check forest_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (forest_eqb x y).
  Redirect "tmp" Check tree_eqb_OK_sumbool : forall x y : tree, {x = y} + {x <> y}.
  Redirect "tmp" Check forest_eqb_OK_sumbool : forall x y : forest, {x = y} + {x <> y}.
  Redirect "tmp" Elpi Query derive.eqbOK lp:{{
    eqbok-for {{:gref tree}} _,
    eqbok-for {{:gref forest}} _
  }}.
End EqbOKStandaloneFirst.

Module EqbOKStandaloneSecond.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect)] derive tree.
  Elpi derive.eqbOK forest.

  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check forest_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (forest_eqb x y).
  Redirect "tmp" Check tree_eqb_OK_sumbool : forall x y : tree, {x = y} + {x <> y}.
  Redirect "tmp" Check forest_eqb_OK_sumbool : forall x y : forest, {x = y} + {x <> y}.
End EqbOKStandaloneSecond.

Module EqbOKMetaFirst.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK)] derive tree.

  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check forest_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (forest_eqb x y).
  Redirect "tmp" Check tree_eqb_OK_sumbool : forall x y : tree, {x = y} + {x <> y}.
  Redirect "tmp" Check forest_eqb_OK_sumbool : forall x y : forest, {x = y} + {x <> y}.
End EqbOKMetaFirst.

Module EqbOKMetaSecond.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK)] derive forest.

  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check forest_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (forest_eqb x y).
  Redirect "tmp" Check tree_eqb_OK_sumbool : forall x y : tree, {x = y} + {x <> y}.
  Redirect "tmp" Check forest_eqb_OK_sumbool : forall x y : forest, {x = y} + {x <> y}.
End EqbOKMetaSecond.

Module EqbOKPrefixSecond.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK), prefix="custom_"] derive forest.

  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check tree_eqb_OK_sumbool : forall x y : tree, {x = y} + {x <> y}.
  Redirect "tmp" Check custom_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (custom_eqb x y).
  Redirect "tmp" Check custom_eqb_OK_sumbool : forall x y : forest, {x = y} + {x <> y}.
End EqbOKPrefixSecond.

Module EqbOKChainVisibility.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK)] derive forest.

  Redirect "tmp" Check tree_eqb_correct : forall x y : tree, tree_eqb x y = true -> x = y.
  Redirect "tmp" Check forest_eqb_correct : forall x y : forest, forest_eqb x y = true -> x = y.
  Redirect "tmp" Check tree_eqb_OK : forall x y : tree, Datatypes.reflect (x = y) (tree_eqb x y).
  Redirect "tmp" Check forest_eqb_OK : forall x y : forest, Datatypes.reflect (x = y) (forest_eqb x y).
End EqbOKChainVisibility.

Module EqbOKTripleFromBeta.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.CyclicTriple.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK)] derive beta.

  Redirect "tmp" Check alpha_eqb_OK : forall x y : alpha, Datatypes.reflect (x = y) (alpha_eqb x y).
  Redirect "tmp" Check beta_eqb_OK : forall x y : beta, Datatypes.reflect (x = y) (beta_eqb x y).
  Redirect "tmp" Check gamma_eqb_OK : forall x y : gamma, Datatypes.reflect (x = y) (gamma_eqb x y).
  Redirect "tmp" Check alpha_eqb_OK_sumbool : forall x y : alpha, {x = y} + {x <> y}.
  Redirect "tmp" Check beta_eqb_OK_sumbool : forall x y : beta, {x = y} + {x <> y}.
  Redirect "tmp" Check gamma_eqb_OK_sumbool : forall x y : gamma, {x = y} + {x <> y}.
End EqbOKTripleFromBeta.

Module EqbOKTripleFromGamma.
  From elpi.apps Require Import derive.eqbOK.

  Import test_derive_corelib.Mutual.CyclicTriple.

  #[only(param1,param1_functor,param1_inhab,induction,eqType_ast,tag,fields,eqb,eqbcorrect,eqbOK)] derive gamma.

  Redirect "tmp" Check alpha_eqb_OK : forall x y : alpha, Datatypes.reflect (x = y) (alpha_eqb x y).
  Redirect "tmp" Check beta_eqb_OK : forall x y : beta, Datatypes.reflect (x = y) (beta_eqb x y).
  Redirect "tmp" Check gamma_eqb_OK : forall x y : gamma, Datatypes.reflect (x = y) (gamma_eqb x y).
End EqbOKTripleFromGamma.
