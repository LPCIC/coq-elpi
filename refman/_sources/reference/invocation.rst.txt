Invocation of Elpi code
=========================

- ``Elpi <qname> <argument>*.`` invokes the ``main`` predicate of the
  ``<qname>`` program passing a possible empty list of arguments. This is
  how you invoke a command.
- ``elpi <qname> <argument>*.`` invokes the ``solve`` predicate of the
  ``<qname>`` program passing a possible empty list of arguments and the
  current goal. This is how you invoke a tactic.
- ``Elpi Export <qname> [As <other-qname>]`` makes it possible to invoke
  command ``<qname>`` (or ``<other-qname>`` if given) without the ``Elpi``
  prefix, or invoke tactic ``<qname>`` in the middle of a term just writing
  ``<qname> args`` instead of ``ltac:(elpi <qname> args)``. Note that in the
  case of tactics, all arguments are considered to be terms. Moreover,
  remember that one can use ``Tactic Notation`` to give the tactic a better
  syntax and a shorter name when used in the middle of a proof script.
  Commands can declare the behavior of starting/ending a proof by,
  respectively, using ``#[proof="begin"] Elpi Export ..`` and
  ``#[proof="end"] Elpi Export ..``. Starting the proof can depend on the
  presence of an attribute, for example
  ``#[proof(begin_if="interactive")] Elpi Export foo`` will make ``foo`` not
  open a proof, while ``#[interactive] foo`` will open a proof. See also the
  ``main-interp-proof`` and ``main-interp-qed`` entry points in
  :doc:`builtins`.

where ``<argument>`` can be:

- a number, e.g. ``3``, represented in Elpi as ``(int 3)``
- a string, e.g. ``"foo"`` or ``bar.baz``, represented in Elpi as
  ``(str "foo")`` and ``(str "bar.baz")``. Rocq keywords and symbols are
  recognized as strings, e.g. ``=>`` requires no quotes. Quotes are
  necessary if the string contains a space or a character that is not
  accepted for qualified identifiers, or if the string is ``Definition``,
  ``Axiom``, ``Record``, ``Structure``, ``Inductive``, ``CoInductive``,
  ``Variant`` or ``Context``.
- a term, e.g. ``(3)`` or ``(f x)``, represented in Elpi as ``(trm ...)``.
  Note that terms always require parentheses, that is ``3`` is a number
  while ``(3)`` is a Rocq term and depending on the context could be a
  natural number (i.e. ``S (S (S O))``) or a ``Z`` or ... See also the
  sections below on terms as arguments and Ltac variables.

Commands also accept the following arguments (the syntax is as close as
possible to the Rocq one: ``[...]`` means optional, ``*`` means 0 or more).
See the ``argument`` data type in :doc:`builtins` for their HOAS encoding.
See also the section on terms as arguments below.

- ``Definition`` *name* *binder*\* [``:`` *term*] ``:=`` *term*
- ``Axiom`` *name* ``:`` *term*
- [ ``Record`` | ``Structure`` ] *name* *binder*\* [``:`` *sort*] ``:=``
  [*name*] ``{`` *name* ``:`` *term* ``;`` \* ``}``
- [ ``Inductive`` | ``CoInductive`` | ``Variant`` ] *name* *binder*\*
  [``|`` *binder*\*] [``:`` *term*] ``:=`` ``|`` *name* *binder*\* ``:`` *term* \*
- ``Context`` *binder*\*

Ltac variables
---------------

Tactics also accept Ltac variables as follows:

- ``ltac_string:(v)`` (for ``v`` of type ``string`` or ``ident``)
- ``ltac_int:(v)`` (for ``v`` of type ``int`` or ``integer``)
- ``ltac_term:(v)`` (for ``v`` of type ``constr`` or ``open_constr`` or
  ``uconstr`` or ``hyp``)
- ``ltac_open_term:(v)`` (for ``v`` of type ``uconstr``)
- ``ltac_(string|int|term|open_term)_list:(v)`` (for ``v`` of type ``list``
  of ...)
- ``ltac_tactic:(t)`` (for ``t`` of type ``tactic``)
- ``ltac_attributes:(v)`` (for ``v`` of type ``attributes``)

For example:

.. code-block:: coq

   Tactic Notation "tac" string(X) ident(Y) int(Z) hyp(T) constr_list(L) simple_intropattern_list(P) uconstr(U) tactic(TA) :=
     elpi tac ltac_string:(X) ltac_string:(Y) ltac_int:(Z) ltac_term:(T) ltac_term_list:(L) ltac_tactic:(intros P) ltac_open_term:(U) ltac_tactic:(TA).

lets one write ``tac "a" b 3 H t1 t2 t3 [|m] u ta`` in any Ltac context.
Arguments are first interpreted by Ltac according to the types declared in
the tactic notation and then injected in the corresponding Elpi argument.
For example ``H`` must be an existing hypothesis, since it is typed with the
``hyp`` Ltac type, but in Elpi it will appear as a term, e.g. ``trm c0``.
Similarly ``t1``, ``t2`` and ``t3`` are checked to be well typed and to
contain no unresolved implicit arguments, since this is what the ``constr``
Ltac type means. If they were typed as ``open_constr`` or ``uconstr``, the
last or both checks would be respectively skipped. In any case they are
passed to the Elpi code as ``trm ...``. Both ``"a"`` and ``b`` are passed to
Elpi as ``str ...``. Argument ``U`` flagged as ``ltac_open_term`` can mention
free variables. The Elpi tactic receives ``open-trm N F`` where ``N`` is the
number of free variables in ``U`` and ``F`` is ``fun x1 => ... fun xN => U``.
Argument ``TA`` is received as ``tac T`` where ``T`` is an (opaque) tactic
that can be called via the ``coq.ltac.*`` APIs. Finally, ``ltac_term:(T)``
and ``(T)`` are *not* synonyms: the former must be used when defining tactic
notations, the latter when invoking elpi tactics directly. ``\`(T)`` can be
used to pass an open term to ``elpi tactic ...``.

Attributes
-----------

Attributes are supported in both commands and tactics. Examples:

- ``#[ att ] Elpi cmd``
- ``#[ att ] cmd`` for a command ``cmd`` exported via ``Elpi Export cmd``
- ``#[ att ] elpi tac``
- ``Tactic Notation ... attributes(A) ... := ltac_attributes:(A) elpi tac``.
  Due to a parsing conflict in Rocq's grammar, at the time of writing this
  code:

  .. code-block:: coq

     Tactic Notation "#[" attributes(A) "]" "tac" :=
       ltac_attributes:(A) elpi tac.

  has the following limitation:

  - ``#[ att ] tac.`` does not parse
  - ``(#[ att ] tac).`` works
  - ``idtac; #[ att ] tac.`` works

Terms as arguments
--------------------

Since version 1.15, terms passed to Elpi commands via ``(term)`` or via a
declaration (like ``Record``, ``Inductive`` ...) are in elaborated format by
default. This means that all Rocq notational facilities are available, like
deep pattern matching, or tactics in terms. One can use the attribute
``#[arguments(raw)]`` to declare a command which instead takes arguments in
raw format. In that case, notations are unfolded, implicit arguments are
expanded (holes ``_`` are added) and lexical analysis is performed (global
names and bound names are identified, holes are applied to bound names in
scope), but deep pattern matching or tactics in terms are not supported, and
in particular type checking/inference is not performed. One can use the
``coq.typecheck`` or ``coq.elaborate-skeleton`` APIs to fill in implicit
arguments and insert coercions on raw terms.

The attribute ``#[arguments(raw(located))]`` passes arguments in raw format,
like ``#[arguments(raw)]``, and also records where each subterm comes from:
each subterm written by the user is wrapped in the term constructor
``located : term -> loc -> term``. Implicit arguments and other holes that
Rocq adds are not wrapped, nor are subterms that have the same location as
their closest located ancestor: for example the number ``1`` is passed as
``located (app [global S, global O]) Loc``, and in ``x + 1`` the head
``Nat.add`` is not located since its location is the one of the whole
notation. Locations are only available in raw format,
elaborated arguments never carry them. Use ``loc.fields`` to inspect a
location, for example to report an error at a precise subterm.

.. code-block:: coq

   #[arguments(raw(located))] Elpi Command show_locs.
   Elpi Accumulate lp:{{
     main [trm (located T L)] :- coq.say T "at" L.
   }}.
   Elpi show_locs (fun x : nat => x + 1).

When a term is read back by Rocq, for example by ``coq.typecheck`` or
``coq.env.add-const``, the ``located`` wrappers are dropped. The predicates
of the Elpi library that inspect terms, like ``whd``,
``coq.safe-dest-app`` or ``coq.typecheck-indt-decl``, see through them,
while ``copy`` and ``fold-map`` keep them. ``coq.elaborate-skeleton`` and
``coq.elaborate-ty-skeleton`` pass the locations to Rocq: an error message
they return starts with the location of the faulty subterm, when Rocq gives
one, in the format used by Elpi
``File "...", line ..., column ..., characters ...-...:``.

The ``coq.diagnostic->loc Diag OLoc Diag1`` API parses this header: ``OLoc``
is ``some Loc`` and ``Diag1`` is the message without the header, or ``OLoc``
is ``none``. The ``@located! OLoc`` option makes ``coq.say``, ``coq.warn``,
``coq.error``, ``coq.ltac.fail`` and the other printing APIs report their
message at ``Loc`` (``none`` means no location). Note that Rocq currently
reports the errors raised by a tactic at the tactic call. For example:

.. code-block:: elpi

   coq.elaborate-skeleton T _ E Diag,
   if (Diag = ok) (...)
      (coq.diagnostic->loc Diag OLoc (error Msg),
       @located! OLoc ==> coq.error "Ill typed argument:" Msg)

Errors raised by ``std.assert-ok!`` (and in general by
``std.fatal-error-w-data``) are located in the same way, so

.. code-block:: elpi

   std.assert-ok! (coq.elaborate-skeleton T _ E) "Ill typed argument"

reports the error at the subterm of ``T`` that does not type check.
``coq.strip-located T T1`` removes all the ``located`` wrappers from ``T``.

Terms passed to Elpi tactics via tactic notations can be forced to be
elaborated beforehand by declaring the parameters to be of type ``constr``
or ``open_constr``. Arguments of type ``uconstr`` are passed raw.

Parsing arguments from strings
-------------------------------

The ``coq.parse.argument S Raw Scope Arg Diagnostic`` API runs the parser
of command arguments on the string ``S``. It returns the ``argument`` a
command would receive. Pass ``tt`` as ``Raw`` to get it in raw format, as
with ``#[arguments(raw)]``, or ``ff`` to get it elaborated. Terms in
parentheses are interpreted in the notation scope ``Scope``, given by name
or by delimiter (``""`` means no scope). Terms can refer to variables
bound in the Elpi context. If parsing or elaboration fails, ``Diagnostic``
is ``error Msg``.

.. code-block:: elpi

   coq.parse.argument "(1 + 2)" ff "nat" (trm T) ok,
   coq.parse.argument "Definition d : nat := 1" ff "" (const-decl _ _ _) ok,
   pi x\ decl x `x` {{ nat }} =>
     coq.parse.argument "(x + 1)" tt "" (trm {{ lp:x + 1 }}) ok

Testing/debugging
-------------------

- ``Elpi Query [<qname>] <code>`` runs ``<code>`` in the current program (or
  in ``<qname>`` if specified).
- ``Elpi Query [<qname>] <synterp-code> <interp-code>`` runs
  ``<synterp-code>`` in the current (synterp) program (or in ``<qname>`` if
  specified) and ``<interp-code>`` in the current program (or ``<qname>``).
