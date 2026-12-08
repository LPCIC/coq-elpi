From Corelib Require Import PrimInt63 PrimFloat PrimString.
Register PrimString.string as elpi.pstring.

From elpi_elpi Extra Dependency "elpi_elaborator.elpi" as elab.
From elpi Require Import elpi.

(* #[arguments(raw(located))] wraps each subterm written by the user in
   (located T Loc) *)

Elpi File located.elpi lp:{{

% each located subterm is contained in its located parent
func check-loc term, int, int.
check-loc (located T L) PS PE :- !,
  loc.fields L _ S E _ _,
  if (PS =< S, E =< PE) true
     (coq.error "loc" S E "not contained in parent loc" PS PE),
  check-loc T S E.
check-loc (app L) S E :- !, std.forall L (x\ check-loc x S E).
check-loc (fun _ T F) S E :- !, check-loc T S E, pi x\ check-loc (F x) S E.
check-loc (prod _ T F) S E :- !, check-loc T S E, pi x\ check-loc (F x) S E.
check-loc (let _ T B F) S E :- !,
  check-loc T S E, check-loc B S E, pi x\ check-loc (F x) S E.
check-loc (match T R B) S E :- !,
  check-loc T S E, check-loc R S E, std.forall B (x\ check-loc x S E).
check-loc (fix _ _ T F) S E :- !, check-loc T S E, pi x\ check-loc (F x) S E.
check-loc _ _ _.

func check-located term.
check-located T :- check-loc T 0 1000000000.

func count-located term -> int.
count-located T N :-
  (pi T L A A2 T1 A1\ fold-map (located T L) A (located T1 L) A2 :-
     A1 is A + 1, fold-map T A1 T1 A2) =!=> fold-map T 0 _ N.

func check-arity arity.
check-arity (parameter _ _ T F) :- check-located T, pi x\ check-arity (F x).
check-arity (arity T) :- check-located T.

func check-ctx context-decl.
check-ctx context-end.
check-ctx (context-item _ _ T none F) :- check-located T, pi x\ check-ctx (F x).
check-ctx (context-item _ _ T (some B) F) :-
  check-located T, check-located B, pi x\ check-ctx (F x).

}}.

#[arguments(raw(located))] Elpi Command located.
Elpi Accumulate File located.elpi.
Elpi Accumulate lp:{{

main [trm T] :- !,
  coq.say "located:" T,
  std.assert! (T = located _ _) "the term is not located",
  check-located T,
  count-located T N,
  coq.say N "located subterms",
  std.assert! (N >= 3) "too few located subterms",
  % readback drops located
  std.assert-ok! (coq.typecheck T Ty) "illtyped",
  coq.say "type:" Ty,
  coq.term->string T S,
  coq.say "printed:" S.

main [const-decl N (some BO) A] :- !,
  check-located BO,
  check-arity A,
  std.assert! (count-located BO NB, NB > 0) "body not located",
  coq.arity->term A TY,
  std.assert-ok! (coq.typecheck BO TY) "illtyped definition",
  coq.env.add-const N BO TY _ _.

main [ctx-decl C] :- !,
  check-ctx C,
  std.assert! (C = context-item _ _ (located _ _) _ _) "context not located".

main [indt-decl D] :- !,
  coq.say "indt:" D,
  std.assert! (D = parameter _ _ (located _ _) _ ; D = record _ _ _ (field _ _ (located _ _) _))
    "inductive not located",
  std.assert-ok! (coq.typecheck-indt-decl D) "illtyped inductive",
  coq.env.add-indt D _.

}}.

Elpi located (fun x : nat => x + 1).
Elpi located (forall A : Type, A -> A).
Elpi located (let y := 3 in match y with O => true | S _ => false end).
Elpi located (@eq_refl nat 0).
Elpi located (S _).

Elpi located Definition located_def (n : nat) : nat := S n.
Check located_def : nat -> nat.

Elpi located Context (A : Type) (a : A).

Elpi located Inductive located_ind (A : Type) : nat -> Type :=
  | located_k1 : located_ind A 0
  | located_k2 (n : nat) : A -> located_ind A n -> located_ind A (S n).
Check located_k2 : forall A n, A -> located_ind A n -> located_ind A (S n).

Elpi located Record located_rec := { located_f1 : nat; located_f2 : located_f1 = located_f1 }.
Check located_f2 : forall r : located_rec, located_f1 r = located_f1 r.

(* a subterm with the same location of its parent is not located, e.g. the
   expansion of number notations *)

#[arguments(raw(located))] Elpi Command located_shape.
Elpi Accumulate lp:{{
main [str "one", trm T] :-
  std.assert! (T = located (app [global (indc _), global (indc _)]) _) "1 not S O".
main [str "plus", trm T] :-
  std.assert! (T = located (fun _ (located (global _) _) x\
                 located (app [global (const _), located x _,
                               located (app [global (indc _), global (indc _)]) _]) _) _)
    "wrong shape".
main [str "app", trm T] :-
  std.assert! (T = located (app [located (global _) _, located (global _) _]) _)
    "wrong shape".
}}.
Elpi located_shape "one" (1).
Elpi located_shape "plus" (fun x : nat => x + 1).
Elpi located_shape "app" (S O).

(* the code in elpi/ sees through located *)

#[arguments(raw(located))] Elpi Command located_lib.
Elpi Accumulate lp:{{
main [str "safe-dest-app", trm T] :-
  coq.safe-dest-app T (global (indc _)) [_].
main [str "term->gref", trm T] :-
  coq.term->gref T (indc _).
main [str "whd", trm T] :-
  whd T [] (global (indc _)) [_].
main [str "count-prods", trm T] :-
  coq.count-prods T 2.
main [str "arity->sort", trm T] :-
  coq.arity->sort T (typ _).
main [str "subst-prod", trm T] :-
  coq.subst-prod [{{ 0 }}] T R,
  std.assert-ok! (coq.unify-eq R {{ 0 = 0 }}) "wrong subst-prod".
main [str "prod->fun", trm T] :-
  coq.prod->fun T (fun _ _ _).
main [str "strip-located", trm T] :-
  coq.strip-located T T1,
  std.assert! (T1 = fun _ (global _) x\ app [global _, x, app [global _, global _]])
    "located nodes left".
main [str "mk-app", trm T] :-
  coq.mk-app T [{{ 0 }}] R, hd-beta-zeta-reduce R (app [global (indc _), _]).
}}.
Elpi located_lib "safe-dest-app" (S 0).
Elpi located_lib "term->gref" (S 0).
Elpi located_lib "whd" ((fun x : nat => S x) 3).
Elpi located_lib "count-prods" (nat -> nat -> nat).
Elpi located_lib "arity->sort" (nat -> Type).
Elpi located_lib "subst-prod" (forall x : nat, @eq nat x x).
Elpi located_lib "prod->fun" (forall x : nat, x = x).
Elpi located_lib "mk-app" (fun x : nat => S x).
Elpi located_lib "strip-located" (fun x : nat => x + 1).

#[arguments(raw(located))] Elpi Command located_elab.
Elpi Accumulate File elab.
Elpi Accumulate lp:{{
main [trm T] :-
  of T Ty R,
  coq.say "of:" R ":" Ty,
  std.assert-ok! (coq.typecheck R Ty) "illtyped".
}}.
Elpi located_elab (fun x : nat => x + 1).
Elpi located_elab (match 3 with O => true | S _ => false end).

(* coq.elaborate-skeleton keeps the locations and reports them in errors *)

#[arguments(raw(located))] Elpi Command located_skel.
Elpi Accumulate lp:{{
main [str "ok", trm T] :-
  std.assert-ok! (coq.elaborate-skeleton T _ E) "elaboration failed",
  std.assert-ok! (coq.typecheck E _) "illtyped".
main [str "ko", str Expected, trm T] :-
  coq.elaborate-skeleton T _ _ (error Msg),
  coq.say Msg,
  std.assert! (rex.match Expected Msg) "the error is not located where expected".
}}.
Elpi located_skel "ok" (fun n : nat => match n with O => true | S _ => false end).
Elpi located_skel "ok" (fix f (n : nat) {struct n} : nat := match n with O => O | S m => f m end).
Elpi located_skel "ok" (let y := 3 in S y).
Elpi located_skel "ok" (forall A : Type, A -> A).
Elpi located_skel "ko" "^File .*, line [0-9]+, column [0-9]+, characters [0-9]+-[0-9]+:$" (fun x : nat => x + true).

(* coq.diagnostic->loc and @located! *)

#[arguments(raw(located))] Elpi Command located_diag.
Elpi Accumulate lp:{{
% the location parsed from the error message is the one of the argument
main [str "roundtrip", trm (located (fun _ _ x\ located (app [_, _, located _ LT]) _) _ as T)] :-
  coq.elaborate-skeleton T _ _ D,
  coq.diagnostic->loc D (some L) D1,
  loc.fields L File S E Line LS,
  loc.fields LT File S E Line LS,
  D1 = error M,
  std.assert! (not (rex.match "^File" M)) "the header was not removed".
main [str "unlocated"] :-
  coq.diagnostic->loc (error "no header") none (error "no header"),
  coq.diagnostic->loc ok none ok.
main [str "error", trm (located (fun _ _ x\ located (app [_, _, located _ L]) _) _)] :-
  @located! (some L) ==> coq.error "bad argument".
main [str "none"] :- @located! none ==> coq.error "no location".
main [str "say", trm (located _ L)] :- @located! (some L) ==> coq.say "said here".
main [str "warn", trm (located _ L)] :- @located! (some L) ==> coq.warn "warned here".
main [str "assert", trm T] :-
  std.assert-ok! (coq.elaborate-skeleton T _ _) "elaboration failed".
}}.
Elpi located_diag "roundtrip" (fun x : nat => x + true).
Elpi located_diag "unlocated".
Fail Elpi located_diag "error" (fun x : nat => x + true).
Fail Elpi located_diag "none".
Elpi located_diag "say" (fun x : nat => x).
Elpi located_diag "warn" (fun x : nat => x).
Fail Elpi located_diag "assert" (fun x : nat => x + true).

(* coq.ltac.fail honors @located! (currently Rocq reports errors raised by
   tactics at the tactic call anyway) *)
Elpi Tactic located_fail.
Elpi Accumulate lp:{{
solve _ _ :-
  coq.diagnostic->loc (error "File \"foo.v\", line 1, column 2, characters 2-4:\nboom") OL (error "boom"),
  std.assert! (OL = some _) "header not parsed",
  @located! OL ==> coq.ltac.fail 0 "located failure".
}}.
Goal True. Proof. Fail elpi located_fail. Abort.

(* non regression: no located without the attribute *)

#[arguments(raw)] Elpi Command not_located_raw.
Elpi Accumulate File located.elpi.
Elpi Accumulate lp:{{
main [trm T] :- count-located T 0.
}}.
Elpi not_located_raw (fun x : nat => x + 1).

Elpi Command not_located_elab.
Elpi Accumulate File located.elpi.
Elpi Accumulate lp:{{
main [trm T] :- count-located T 0.
}}.
Elpi not_located_elab (fun x : nat => x + 1).

#[arguments(raw=yes)] Elpi Command not_located_raw_yes.
Elpi Accumulate File located.elpi.
Elpi Accumulate lp:{{
main [trm T] :- count-located T 0, not (T = app _).
}}.
Elpi not_located_raw_yes (fun x : nat => x + 1).

Fail #[arguments(raw(bogus))] Elpi Command bad_args.
