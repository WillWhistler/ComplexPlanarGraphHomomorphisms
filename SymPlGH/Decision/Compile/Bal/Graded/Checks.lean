module

public import SymPlGH.Decision.Compile.Bal.Graded.Part
public import SymPlGH.Decision.Compile.Bal.Graded.RequestCode

/-!
# The listed checks of the grading part

See Section 44. From a shape `s` and a grading part `g` the programs below
compute the matrix identities and the memberships that the checks of a grading letter require, in the
forms of `Forms` (the readings of a flat reading with the letter table `ltabOf s g`):

* for a grading letter `s` with cup `d_s : 1 → s̄ s` (Section 44): `d_s ≫ d_s^† = λ_s`, `λ_s λ_s⁻¹ = 1`, and the
  snakes `λ⁻¹ ≫ (c_s ▷ s) ≫ α ≫ (s ◁ d_s^†) ≫ ρ = 1_s` and
  `ρ⁻¹ ≫ (s̄ ◁ c_s) ≫ α⁻¹ ≫ (d_s^† ▷ s̄) ≫ λ = 1_{s̄}` (`letIds`);
* for the unit and every letter `A` of `T`, a presentation of `F_s(A)` by a sum of words (Section 44): maps
  `j_i : F_s(A) → P_i` with `Σ_i j_i j_i^† = 1` and every block `j_i^† j_k` in `T` (`wrapIds`, `wrapMems`);
  the outside actions `ρ_A = q_{A,1}`, `ℓ_A = q_{1,A}` on the unit and the letters, the wraps `F_s(f)` of the
  generators of the whole category and the second cup `c_s` in `T`, each read in every block of the word
  coordinates of the presentations (`letMems`); the presentation of the wrap of a word is that of
  `WrapData.wp`: on a product, the adjoint of the comparison followed by the products of the summands of the
  presentations of the factors (`wpj`);
* the action checks of Section 43 on the letters outside the shape (`outerIds`): the grading letters and the
  objects `B_r`, `A_Z` and the bridges may be outer letters, with codes after those of the shape (`nO`), their
  sizes and the slots of the actions of the reference;
* for every legal rule (Section 44): the object `B_r` presented by a sum of words,
  `R ≫ R^† = κ_r`, `κ_r κ_r⁻¹ = 1` between the strands of the two strings (`strandOf`, the nested
  products of `listS`), and the check in the form `N_r(X) : F_u(X) B_r → B_r F_v(X)` of `RuleD.N` at the
  unit and every letter of `T`, read in the presentations of the wraps through the strings (`wrS`) and of
  `B_r` (`ruleIds`, `ruleMems`, `ruleNMems`).

The test `gpOK` requires every computed identity among the further identities of the shape and every
computed membership among the requests of the grading part (`witnessed`), the map tests
of the listed maps of the grading part (`rdIds`, `slotsG`: the projections fix them and they intertwine the
actions of the reference), a grading letter entry for both signs of every factor, nonempty words, together with
the combinatorial conditions: factor orders different from `1`, one grading letter for every valid
(factor, sign) with codes of the letter table, outer letters whose action slots have their sizes, a presentation
for every grading letter and every object, the words of the presentations and of the generators in the letters
of the shape, the basis slots the literal unit columns and the action slots of the size of their letters, the
two complete reductions of every overlap ending at the same string, and an entry for every legal rule.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal

/-- **The letter table of a certificate**: the reference and the letters of the shape, then the outer
letters of the grading part. -/
def ltabOf (s : Shape) (g : GPart) : LTab :=
  (s.kdim, s.kdim :: s.dims ++ g.outer.map (·.1),
    (List.range (s.dims.length + 1)).map (fun c => s.actL.getD c []) ++ g.outer.map (·.2.1),
    (List.range (s.dims.length + 1)).map (fun c => s.actR.getD c []) ++ g.outer.map (·.2.2), g.basis)

/-- The codes of the letter table of a grading part: the letters of the shape, then its outer letters. -/
def nO (s : Shape) (g : GPart) : ℕ := s.dims.length + g.outer.length

/-- The objects whose wraps are presented: the unit and the letters of `T`. -/
def objCodes (s : Shape) : List ℕ := List.range (s.dims.length + 1)

/-- The valid grading letters of a factor list. -/
def validLets (fac : List ℕ) : List LetC :=
  (List.range fac.length).flatMap fun i => if ordAt fac i = 0 then [(i, true), (i, false)] else [(i, true)]

/-! ### Presentations by sums of words -/

/-- The presenting maps of the summands of a listed presentation of an object with letter list `X`. -/
def presJs (X : List ℕ) (ss : List SumC) : List TM := ss.map fun x => LTab.tslot X x.1 x.2

/-- The identity `Σ_i j_i j_i^† = 1` of a listed presentation of an object with letter list `X`. -/
def sumId (V : LTab) (X : List ℕ) (js : List TM) : List MTok × List MTok :=
  (sumTerms (js.map fun j => (tcomp j (tadj j)).2.2), (V.tid X).2.2)

/-- The memberships of the blocks `j_i^† j_k` of the range projection of a listed presentation. -/
def blockMems (js : List TM) : List (List ℕ × List ℕ × List MTok) :=
  js.flatMap fun j => js.map fun k => (j.2.1, k.2.1, (tcomp (tadj j) k).2.2)

/-- The membership of a map read in the word coordinates of two summands. -/
def memOf (jA jB f : TM) : List ℕ × List ℕ × List MTok :=
  (jA.2.1, jB.2.1, (tcomp (tcomp (tadj jA) f) jB).2.2)

/-- The memberships of a map read in every block of the word coordinates of two presented objects. -/
def memsOf (LA LB : List TM) (f : TM) : List (List ℕ × List ℕ × List MTok) :=
  LA.flatMap fun a => LB.map fun b => memOf a b f

/-- The presenting maps of the product of two presented objects: the products of their summands. -/
def pairsT (V : LTab) (LA LB : List TM) : List TM := LA.flatMap fun a => LB.map fun b => V.ttens a b

/-- The scalar identity `a a' = 1`. -/
def invId (a a' : ℕ) : List MTok × List MTok := ([(0, a, 0), (0, a', 0), (2, 0, 0)], [(1, 1, 0)])

/-! ### One grading letter -/

section Letter

variable (V : LTab) (ℓ : GLetC) (W : List WrapC) (li : ℕ)

/-- The first slot size of the reading. -/
def lS : ℕ := ℓ.2.1.1
/-- The second slot size of the reading. -/
def lSb : ℕ := ℓ.2.1.2
/-- The cup `d_s : 1 → s̄ s`. -/
def cupT : TM := LTab.tslot [0] [lSb ℓ, lS ℓ] ℓ.2.2.1.1
/-- The second cup `c_s : 1 → s s̄`. -/
def cupRT : TM := LTab.tslot [0] [lS ℓ, lSb ℓ] ℓ.2.2.2

/-- The wrap `F_s(A) = s A s̄` of a letter list. -/
def wrapL (A : List ℕ) : List ℕ := [lS ℓ] ++ A ++ [lSb ℓ]

/-- The wrap of a map. -/
def fmT (f : TM) : TM := V.twl [lS ℓ] (V.twr f [lSb ℓ])

/-- The contraction `(X s̄)(s Y) → X Y` by `d_s^†`. -/
def kapT (X Y : List ℕ) : TM :=
  tcomp (V.tassoc X [lSb ℓ] ([lS ℓ] ++ Y))
    (V.twl X (tcomp (tcomp (V.tassoc [lSb ℓ] [lS ℓ] Y) (V.twr (tadj (cupT ℓ)) Y)) (V.tlam Y)))

/-- **The comparison** `q_{A,B} : F_s(A) F_s(B) → F_s(AB)`. -/
def muT (A B : List ℕ) : TM :=
  tcomp (V.tassoc [lS ℓ] (A ++ [lSb ℓ]) ([lS ℓ] ++ B ++ [lSb ℓ]))
    (V.twl [lS ℓ] (tcomp (kapT V ℓ A (B ++ [lSb ℓ])) (V.tassoc A B [lSb ℓ])))

/-- The right outside action `ρ_A = q_{A,1}`. -/
def rhoT (A : List ℕ) : TM := tcomp (muT V ℓ A [0]) (fmT V ℓ (V.trho A))
/-- The left outside action `ℓ_B = q_{1,B}`. -/
def ellT (B : List ℕ) : TM := tcomp (muT V ℓ [0] B) (fmT V ℓ (V.tlam B))

/-- The presentation entry of a grading letter and an object. -/
def findWrap (a : ℕ) : Option WrapC := W.find? fun w => w.1 = li ∧ w.2.1 = a

/-- The presenting maps `j_i : F_s(A) → P_i` of the summands of an object. -/
def jW (a : ℕ) : List TM :=
  (findWrap W li a).elim [(wrapL ℓ [a], [a], [])] fun w => presJs (wrapL ℓ [a]) w.2.2

/-- One letter in front of a word for the presentation of its wrap: the adjoint of the comparison
followed by the products of the summands of the two presentations. -/
def wpStep (a : ℕ) (st : Option (List TM × List ℕ)) : Option (List TM × List ℕ) :=
  some (st.elim (jW ℓ W li a, [a]) fun p =>
    ((jW ℓ W li a).flatMap fun t => p.1.map fun t' => tcomp (tadj (muT V ℓ [a] p.2)) (V.ttens t t'), a :: p.2))

/-- **The presentation of the wrap of a word** (right-nested, code `0` the empty leaf; `WrapData.wp`). -/
def wpj (X : List ℕ) : List TM := (X.foldr (wpStep V ℓ W li) none).elim (jW ℓ W li 0) (·.1)

/-- **The identities of a grading letter** (Section 44): the norm of the cup, the inverse scalar, both snakes. -/
def letIds : List (List MTok × List MTok) :=
  [teq (tcomp (cupT ℓ) (tadj (cupT ℓ))) (tsmul ℓ.2.2.1.2.1 (V.tid [0])),
    invId ℓ.2.2.1.2.1 ℓ.2.2.1.2.2,
    teq (tcomp (tcomp (tcomp (tcomp (tadj (V.tlam [lS ℓ])) (V.twr (cupRT ℓ) [lS ℓ]))
      (V.tassoc [lS ℓ] [lSb ℓ] [lS ℓ])) (V.twl [lS ℓ] (tadj (cupT ℓ)))) (V.trho [lS ℓ])) (V.tid [lS ℓ]),
    teq (tcomp (tcomp (tcomp (tcomp (tadj (V.trho [lSb ℓ])) (V.twl [lSb ℓ] (cupRT ℓ)))
      (V.tassoc [lSb ℓ] [lS ℓ] [lSb ℓ])) (V.twr (tadj (cupT ℓ)) [lSb ℓ])) (V.tlam [lSb ℓ])) (V.tid [lSb ℓ])]

/-- The identity `Σ_i j_i j_i^† = 1` of a presentation entry. -/
def wrapIds (w : WrapC) : List (List MTok × List MTok) :=
  [sumId V (wrapL ℓ [w.2.1]) (presJs (wrapL ℓ [w.2.1]) w.2.2)]

/-- The memberships of the blocks `j_i^† j_k` of the range projection of a presentation entry. -/
def wrapMems (w : WrapC) : List (List ℕ × List ℕ × List MTok) := blockMems (presJs (wrapL ℓ [w.2.1]) w.2.2)

/-- **The memberships of a grading letter** (Section 44): the outside actions on the unit and the letters, the
wraps of the generators of the whole category, and the second cup, read in every block. -/
def letMems (objs : List ℕ) (gens : List (List ℕ × List ℕ × ℕ)) : List (List ℕ × List ℕ × List MTok) :=
  let jU := jW ℓ W li 0
  (memsOf (pairsT V jU jU) jU (rhoT V ℓ [0]) ++ memsOf (pairsT V jU jU) jU (ellT V ℓ [0])) ++
  (objs.tail.flatMap fun a =>
    memsOf (pairsT V (jW ℓ W li a) jU) (jW ℓ W li a) (rhoT V ℓ [a]) ++
      memsOf (pairsT V jU (jW ℓ W li a)) (jW ℓ W li a) (ellT V ℓ [a])) ++
  (gens.flatMap fun e => memsOf (wpj V ℓ W li e.1) (wpj V ℓ W li e.2.1) (fmT V ℓ (LTab.tslot e.1 e.2.1 e.2.2))) ++
  memsOf [V.tid [0]] jU (tcomp (cupRT ℓ) (V.twl [lS ℓ] (tadj (V.tlam [lSb ℓ]))))

end Letter

/-! ### The actions on the outer letters -/

section Outer

variable (V : LTab)

/-- The trace of a square matrix expression in the unit columns `e_m` of the reference. -/
def traceT (M : List MTok) : List MTok :=
  sumTerms ((List.range V.kd).map fun m =>
    [(0, V.eCol m, 0), (4, 0, 0)] ++ M ++ [(2, 0, 0), (0, V.eCol m, 0), (2, 0, 0)])

/-- The structure constant `τ(L_l L_i L_j)` as a `1 × 1` expression. -/
def cstT (l i j : ℕ) : List MTok :=
  traceT V [(0, V.aL 0 l, 0), (0, V.aL 0 i, 0), (2, 0, 0), (0, V.aL 0 j, 0), (2, 0, 0)]

/-- **The action identities of a letter code** (Section 43, `LetterChecks`). -/
def outerIds (c : ℕ) : List (List MTok × List MTok) :=
  let k := V.kd
  let L := fun i => [((0 : ℕ), V.aL c i, (0 : ℕ))]
  let R := fun i => [((0 : ℕ), V.aR c i, (0 : ℕ))]
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    (L i ++ L j ++ [(2, 0, 0)], sumTerms ((List.range k).map fun l => cstT V l i j ++ L l ++ [(3, 0, 0)]))) ++
  [(sumTerms ((List.range k).map fun i => traceT V [(0, V.aL 0 i, 0)] ++ L i ++ [(3, 0, 0)]),
    [(1, V.dimC c, 0)])] ++
  ((List.range k).map fun i => (L i ++ [(4, 0, 0)], L i)) ++
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    (R i ++ R j ++ [(2, 0, 0)], sumTerms ((List.range k).map fun l => cstT V l j i ++ R l ++ [(3, 0, 0)]))) ++
  [(sumTerms ((List.range k).map fun i => traceT V [(0, V.aL 0 i, 0)] ++ R i ++ [(3, 0, 0)]),
    [(1, V.dimC c, 0)])] ++
  ((List.range k).map fun i => (R i ++ [(4, 0, 0)], R i)) ++
  ((List.range k).flatMap fun i => (List.range k).map fun j => (L i ++ R j ++ [(2, 0, 0)], R j ++ L i ++ [(2, 0, 0)]))

end Outer

/-! ### Rules -/

section Rules

variable (V : LTab) (lets : List GLetC) (W : List WrapC)

/-- The index of the entry of a grading letter. -/
def letIdx (a : LetC) : ℕ := lets.findIdx fun ℓ => decide (ℓ.1 = a)

/-- The entry of a grading letter. -/
def letOf (a : LetC) : GLetC := lets.getD (letIdx lets a) default

/-- The strand of a string as data: `(V, V̄, c, ev)` with the nested cups (`GStrand.prod`). -/
abbrev StrandC := List ℕ × List ℕ × TM × TM

/-- The strand of the empty string (`GStrand.unit`). -/
def unitStrand : StrandC := ([0], [0], tadj (V.tlam [0]), V.tlam [0])

/-- One grading letter in front of a strand: the nested product of the letter's strand and the strand. -/
def strandStep (a : LetC) (st : StrandC) : StrandC :=
  let ℓ := letOf lets a
  ([lS ℓ] ++ st.1, st.2.1 ++ [lSb ℓ],
    tcomp (tcomp (cupRT ℓ) (V.twl [lS ℓ] (tcomp (tadj (V.tlam [lSb ℓ])) (V.twr st.2.2.1 [lSb ℓ]))))
      (V.tid ([lS ℓ] ++ st.1 ++ (st.2.1 ++ [lSb ℓ]))),
    tcomp (tcomp (V.tid (st.2.1 ++ [lSb ℓ] ++ ([lS ℓ] ++ st.1)))
      (V.twl st.2.1 (tcomp (tcomp (V.tid ([lSb ℓ] ++ [lS ℓ] ++ st.1)) (V.twr (tadj (cupT ℓ)) st.1)) (V.tlam st.1))))
      st.2.2.2)

/-- **The strand of a string** (`listS`): the nested product of the strands of its letters. -/
def strandOf (u : List LetC) : StrandC := u.foldr (strandStep V lets) (unitStrand V)

/-- One grading letter in front of the presentation of the wrap of a presented object: for every summand,
the presented wrap of the letter on its word, preceded by the regrouping. -/
def wrStep (a : LetC) (Bs : List TM) : List TM :=
  let ℓ := letOf lets a
  Bs.flatMap fun B => (wpj V ℓ W (letIdx lets a) B.2.1).map fun C =>
    tcomp (V.tid ([lS ℓ] ++ B.1 ++ [lSb ℓ])) (tcomp (fmT V ℓ B) C)

/-- **The presentation of the wrap of a presented object through a string** (`GStrand.wr` of `listS`): the
presenting maps of the summands. -/
def wrS (u : List LetC) (As : List TM) : List TM :=
  u.foldr (wrStep V lets W) (As.map fun A => tcomp (tcomp (V.tlam (A.1 ++ [0])) (V.trho A.1)) A)

/-- The letter list of the wrap of an object through a string. -/
def wrSrc (u : List LetC) (X : List ℕ) : List ℕ :=
  u.foldr (fun a l => [lS (letOf lets a)] ++ l ++ [lSb (letOf lets a)]) (0 :: (X ++ [0]))

/-- The two sides of the strand of a string, placed around `X`, form the wrapped source `wrSrc lets
    u X`. -/
theorem strandOf_wrSrc (X : List ℕ) : ∀ u : List LetC,
    (strandOf V lets u).1 ++ X ++ (strandOf V lets u).2.1 = wrSrc lets u X
  | [] => by simp [strandOf, unitStrand, wrSrc]
  | a :: u => by
    have ih := strandOf_wrSrc X u
    show [lS (letOf lets a)] ++ (strandOf V lets u).1 ++ X ++ ((strandOf V lets u).2.1 ++ [lSb (letOf lets a)]) =
      [lS (letOf lets a)] ++ wrSrc lets u X ++ [lSb (letOf lets a)]
    rw [← ih]; simp [List.append_assoc]

/-- The isometry `R : u → B_r v` of a rule entry, between the strands of the two strings. -/
def ruleR (fac : List ℕ) (r : RulC) : TM :=
  LTab.tslot (strandOf V lets (rLhs fac r.1)).1 (r.2.1.1 ++ (strandOf V lets (rRhs r.1)).1) r.2.2.1

/-- The presenting maps of the summands of a presented object. -/
def presJ (p : PresC) : List TM := presJs p.1 p.2

/-- **The identities of a rule entry** (Section 44): `B_r` presented, `R ≫ R^† = κ_r`, `κ_r κ_r⁻¹ = 1`. -/
def ruleIds (fac : List ℕ) (r : RulC) : List (List MTok × List MTok) :=
  [sumId V r.2.1.1 (presJ r.2.1),
    teq (tcomp (ruleR V lets fac r) (tadj (ruleR V lets fac r))) (tsmul r.2.2.2.1 (V.tid (ruleR V lets fac r).1)),
    invId r.2.2.2.1 r.2.2.2.2]

/-- The memberships of the blocks of the range projection of `B_r`. -/
def ruleMems (r : RulC) : List (List ℕ × List ℕ × List MTok) := blockMems (presJ r.2.1)

/-- The mate on the inner pair `ū B → v̄` (`RuleD.mate`). -/
def mateT (U U' : StrandC) (BX : List ℕ) (R : TM) : TM :=
  tcomp (tcomp (tcomp (tcomp (tcomp (tadj (V.trho (U.2.1 ++ BX))) (V.twl (U.2.1 ++ BX) U'.2.2.1))
    (V.tid (U.2.1 ++ BX ++ U'.1 ++ U'.2.1)))
    (V.twl U.2.1 (tcomp (V.tid (BX ++ U'.1 ++ U'.2.1)) (V.twr (tadj R) U'.2.1))))
    (V.twr U.2.2.2 U'.2.1)) (V.tlam U'.2.1)

/-- **The map with `B_r` bent to the input**, `N_r(X) : F_u(X) B_r → B_r F_v(X)` (`RuleD.N`). -/
def nT (U U' : StrandC) (BX : List ℕ) (R : TM) (X : List ℕ) : TM :=
  tcomp (tcomp (V.twr (V.twr R (X ++ U.2.1)) BX) (V.tid (BX ++ U'.1 ++ X ++ U.2.1 ++ BX)))
    (V.twl BX (V.twl U'.1 (tcomp (V.tid (X ++ U.2.1 ++ BX)) (V.twl X (mateT V U U' BX R)))))

/-- **The memberships of a rule entry** at the unit and at every letter of `T` (`NMem`). -/
def ruleNMems (objs : List ℕ) (fac : List ℕ) (r : RulC) : List (List ℕ × List ℕ × List MTok) :=
  let U := strandOf V lets (rLhs fac r.1)
  let U' := strandOf V lets (rRhs r.1)
  objs.flatMap fun a =>
    memsOf (pairsT V (wrS V lets W (rLhs fac r.1) [V.tid [a]]) (presJ r.2.1))
      (pairsT V (presJ r.2.1) (wrS V lets W (rRhs r.1) [V.tid [a]]))
      (nT V U U' r.2.1.1 (ruleR V lets fac r) [a])

end Rules

/-! ### Overlaps -/

section Overlaps

variable (V : LTab) (lets : List GLetC) (W : List WrapC) (rules : List RulC) (fac : List ℕ)

/-- The entry of a rule code. -/
def ruleOf (r : RuleC) : RulC := (rules.find? fun x => decide (x.1 = r)).getD default

/-- **The regrouping `strand(x ++ y) → strand(x) strand(y)`** (`splitS`): the left unitor at the empty
prefix, the prefix letters whiskered and regrouped. -/
def splitE (x y : List LetC) : TM :=
  x.foldr (fun a e => tcomp (V.twl [lS (letOf lets a)] e) (V.tid ([lS (letOf lets a)] ++ e.2.1)))
    (tadj (V.tlam (strandOf V lets y).1))

/-- The slide `V A → F(A) V` of a strand (`GStrand.slide`). -/
def slideT (P : StrandC) (A : List ℕ) : TM :=
  tcomp (tcomp (tadj (V.trho (P.1 ++ A))) (V.twl (P.1 ++ A) (tadj P.2.2.2))) (V.tid (P.1 ++ A ++ P.2.1 ++ P.1))

/-- **The map of a step** (`StepD.map`): at the string `w`, the rule `r` at the position `k`. -/
def stepMapT (w : List LetC) (k : ℕ) (r : RuleC) : TM :=
  let u := rLhs fac r
  let p := w.take k
  let q := w.drop (k + u.length)
  let e := ruleOf rules r
  let P := strandOf V lets p
  let Q := strandOf V lets q
  let U' := strandOf V lets (rRhs r)
  let BX := e.2.1.1
  let R := ruleR V lets fac e
  let ι₁ := tcomp (splitE V lets p (u ++ q)) (V.twl P.1 (splitE V lets u q))
  let ι₂ := tcomp (splitE V lets p (rRhs r ++ q)) (V.twl P.1 (splitE V lets (rRhs r) q))
  let st := tcomp (tcomp (V.twl P.1 (V.twr R Q.1)) (V.tid (P.1 ++ BX ++ U'.1 ++ Q.1)))
    (V.twr (slideT V P BX) (U'.1 ++ Q.1))
  let obj := wrSrc lets p e.2.1.1
  tcomp (tcomp ι₁ st) (V.twl obj (tadj ι₂))

/-- The steps of a reduction with the strings they act on, and the final string. -/
def annot (steps : List (ℕ × RuleC)) (w : List LetC) : List LetC × List ((ℕ × RuleC) × List LetC) :=
  steps.foldl (fun st kr => (applyAt fac st.1 kr.1 kr.2, st.2 ++ [(kr, st.1)])) (w, [])

/-- One step in front of a reduction: the map, the presenting maps of the summands and the letter list of
the object. -/
def pathStep (x : (ℕ × RuleC) × List LetC) (pr : TM × List TM × List ℕ) : TM × List TM × List ℕ :=
  let e := ruleOf rules x.1.2
  let o := wrS V lets W (x.2.take x.1.1) (presJ e.2.1)
  let oX := wrSrc lets (x.2.take x.1.1) e.2.1.1
  (tcomp (tcomp (stepMapT V lets rules fac x.2 x.1.1 x.1.2) (V.twl oX pr.1)) (V.tid (oX ++ pr.1.2.1)),
    pairsT V o pr.2.1, oX ++ pr.2.2)

/-- **The map and the presented object of a reduction** (`SPath.map`, `SPath.obj`) along the steps
`(position, rule)` from the string `w`: the map, the presenting maps of the summands and the letter list of
the object. -/
def pathT (steps : List (ℕ × RuleC)) (w : List LetC) : TM × List TM × List ℕ :=
  (annot fac steps w).2.foldr (pathStep V lets W rules fac)
    (tadj (V.tlam (strandOf V lets (annot fac steps w).1).1), [V.tid [0]], [0])

/-- The presentation of `V V̄` of a strand (`GStrand.pv`) at the string `w`: the presenting maps of the
summands. -/
def pvT (w : List LetC) : List TM :=
  let S := strandOf V lets w
  (wrS V lets W w [V.tid [0]]).map fun t => tcomp (V.twl S.1 (tadj (V.tlam S.2.1))) t

/-- The bent map `(f 1_{V̄})(1 c)` at a strand (`GStrand.bend`). -/
def bendT (S : StrandC) (A : List ℕ) (f : TM) : TM :=
  tcomp (tcomp (tcomp (tadj (V.trho A)) (V.twl A S.2.2.1)) (V.tid (A ++ S.1 ++ S.2.1))) (V.twr f S.2.1)

/-- **The membership of an overlap** (Lemma 44.1): the two complete reductions `L`, `M` of the first-rule
procedure from the two first choices, and the bent map of `M^† L` at the common output string read in the
presentations of the objects of `M`, and of `L` with `V V̄`. -/
def ovlMem (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) : List (List ℕ × List ℕ × List MTok) :=
  let ps := overlapPaths fac o
  let L := pathT V lets W rules fac ps.1.1 o.1
  let M := pathT V lets W rules fac ps.2.1 o.1
  let S := strandOf V lets ps.1.2
  memsOf M.2.1 (pairsT V L.2.1 (pvT V lets W ps.1.2)) (bendT V S M.2.2 (tcomp (tadj M.1) L.1))

/-- The two complete reductions of an overlap end at the same string. -/
def ovlEq (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) : Bool :=
  decide ((overlapPaths fac o).1.2 = (overlapPaths fac o).2.2)

end Overlaps

/-! ### The test -/

/-- **The identities required by a grading part.** -/
def reqIds (s : Shape) (g : GPart) : List (List MTok × List MTok) :=
  let V := ltabOf s g
  ((List.range g.lets.length).flatMap fun li =>
    letIds V (g.lets.getD li default) ++
      g.wraps.flatMap fun w => if w.1 = li then wrapIds V (g.lets.getD li default) w else []) ++
  ((List.range g.outer.length).flatMap fun m => outerIds V (s.dims.length + 1 + m)) ++
  (g.rules.flatMap (ruleIds V g.lets g.fac))

/-- **The memberships required by a grading part.** -/
def reqMems (s : Shape) (g : GPart) : List (List ℕ × List ℕ × List MTok) :=
  let V := ltabOf s g
  ((List.range g.lets.length).flatMap fun li =>
    letMems V (g.lets.getD li default) g.wraps li (objCodes s) s.catGens ++
      g.wraps.flatMap fun w => if w.1 = li then wrapMems (g.lets.getD li default) w else []) ++
  g.rules.flatMap ruleMems ++ g.rules.flatMap (ruleNMems V g.lets g.wraps (objCodes s) g.fac) ++
  (overlaps g.fac).flatMap (ovlMem V g.lets g.wraps g.rules g.fac)

/-! ### Generated expressions -/

/-- A letter list of letters of the shape: nonempty, codes at most `nT`. -/
def goodL (nT : ℕ) (l : List ℕ) : Bool := decide (l ≠ []) && l.all fun c => decide (c ≤ nT)

/-- **One operation of a generated expression** on a stack of typed forms: `0` a generator of the whole
category (by its index), `1` the identity of a letter list, `2` composition, `3` tensor product, `4` adjoint,
`5` a scalar slot (a `1 × 1` matrix) times a form, `6` the sum of two forms between the same letter lists,
`7`, `8` the left and right unitors of a letter list. -/
def gStep (s : Shape) (V : LTab) (st : Option (List TM)) (op : GOp) : Option (List TM) :=
  st.bind fun st =>
    if op.1 = 0 then
      (if op.2.1 < s.catGens.length then
        some (LTab.tslot (s.catGens.getD op.2.1 default).1 (s.catGens.getD op.2.1 default).2.1
          (s.catGens.getD op.2.1 default).2.2 :: st) else none)
    else if op.1 = 1 then (if goodL s.dims.length op.2.2 then some (V.tid op.2.2 :: st) else none)
    else if op.1 = 2 then
      (if 2 ≤ st.length ∧ (st.getD 1 default).2.1 = (st.getD 0 default).1 then
        some (tcomp (st.getD 1 default) (st.getD 0 default) :: st.drop 2) else none)
    else if op.1 = 3 then
      (if 2 ≤ st.length then some (V.ttens (st.getD 1 default) (st.getD 0 default) :: st.drop 2) else none)
    else if op.1 = 4 then (if 1 ≤ st.length then some (tadj (st.getD 0 default) :: st.drop 1) else none)
    else if op.1 = 5 then
      (if 1 ≤ st.length ∧ s.rows op.2.1 = 1 ∧ s.cols op.2.1 = 1 then
        some (tsmul op.2.1 (st.getD 0 default) :: st.drop 1) else none)
    else if op.1 = 6 then
      (if 2 ≤ st.length ∧ (st.getD 1 default).1 = (st.getD 0 default).1 ∧
          (st.getD 1 default).2.1 = (st.getD 0 default).2.1 then
        some (((st.getD 1 default).1, (st.getD 1 default).2.1,
          (st.getD 1 default).2.2 ++ (st.getD 0 default).2.2 ++ [(5, 0, 0)]) :: st.drop 2) else none)
    else if op.1 = 7 then (if goodL s.dims.length op.2.2 then some (V.tlam op.2.2 :: st) else none)
    else if op.1 = 8 then (if goodL s.dims.length op.2.2 then some (V.trho op.2.2 :: st) else none)
    else none

/-- **The typed form of a generated expression**: exactly one form left on the stack. -/
def gEval (s : Shape) (V : LTab) (ops : List GOp) : Option TM :=
  (ops.foldl (gStep s V) (some [])).bind fun st => if st.length = 1 then st.head? else none

/-- The identity `x + x = x`, saying that the reading of `x` vanishes. -/
def zeroId (x : TM) : List MTok × List MTok := (x.2.2 ++ x.2.2 ++ [(5, 0, 0)], x.2.2)

/-- **A membership is requested** (Section 44.2, "The certificate"; Table 41.format): the completed grading
part lists it among its requests, and the sentence asserts, for each request, the membership with quantified
coefficients over the lists of Lemma 43.1 (`Shape.tableF`). -/
def witnessed (_s : Shape) (g : GPart) (m : List ℕ × List ℕ × List MTok) : Bool :=
  memE (packRequest m) g.mems

/-- The literal unit columns of the reference at the basis slots. -/
def basisLit (s : Shape) (g : GPart) : Bool :=
  decide (g.basis.length = s.kdim) && (List.range s.kdim).all fun i =>
    decide (s.rows (g.basis.getD i 0) = s.kdim ∧ s.cols (g.basis.getD i 0) = 1) &&
    decide (Encodable.encode ((s.mats.getD (g.basis.getD i 0) (0, 0, none)).2.2) =
      Encodable.encode (some (unitCol s.kdim i)))

/-- The action slots of every code of the shape have the size of their letter. -/
def actSizesB (s : Shape) : Bool :=
  (List.range (s.dims.length + 1)).all fun c => (List.range s.kdim).all fun i =>
    decide ((s.rows (s.actLIdx c i) = s.cdim c ∧ s.cols (s.actLIdx c i) = s.cdim c) ∧
      (s.rows (s.actRIdx c i) = s.cdim c ∧ s.cols (s.actRIdx c i) = s.cdim c))

/-- The action slots of every outer letter have the size of the letter. -/
def outerSizesB (s : Shape) (g : GPart) : Bool :=
  (List.range g.outer.length).all fun m => (List.range s.kdim).all fun i =>
    decide ((s.rows ((g.outer.getD m default).2.1.getD i 0) = (g.outer.getD m default).1 ∧
      s.cols ((g.outer.getD m default).2.1.getD i 0) = (g.outer.getD m default).1) ∧
      (s.rows ((g.outer.getD m default).2.2.getD i 0) = (g.outer.getD m default).1 ∧
      s.cols ((g.outer.getD m default).2.2.getD i 0) = (g.outer.getD m default).1))

/-- The outer letters: with outer letters the symmetric letters are letters of the shape, the basis slots are the
literal unit columns, the action slots of the letters of the shape have their sizes and the reference is nonzero;
and the action slots of every outer letter have its size. -/
def outerOK (s : Shape) (g : GPart) : Bool :=
  (decide (g.outer.length = 0) ||
    (decide (s.nsym ≤ s.dims.length) && basisLit s g && actSizesB s && decide (0 < s.kdim))) &&
  outerSizesB s g

/-- The combinatorial conditions of a grading part. -/
def combOK (s : Shape) (g : GPart) : Bool :=
  let nT := s.dims.length
  g.fac.all (fun o => decide (o ≠ 1)) &&
  (validLets g.fac).all (fun a => g.lets.any fun ℓ => decide (ℓ.1 = a)) &&
  g.lets.all (fun ℓ => decide ((0 < lS ℓ ∧ lS ℓ ≤ nO s g) ∧ (0 < lSb ℓ ∧ lSb ℓ ≤ nO s g))) &&
  outerOK s g &&
  (List.range g.lets.length).all (fun li => (objCodes s).all fun a =>
    (findWrap g.wraps li a).isSome) &&
  g.wraps.all (fun w => w.2.2.all fun x => x.1.all fun c => decide (c ≤ nT)) &&
  s.catGens.all (fun e => (e.1 ++ e.2.1).all fun c => decide (c ≤ nT)) &&
  (allRules g.fac).all (fun r => g.rules.any fun x => decide (x.1 = r)) &&
  g.rules.all (fun x => x.2.1.2.all fun y => y.1.all fun c => decide (c ≤ nT)) &&
  (overlaps g.fac).all (ovlEq g.fac) &&
  (decide (g.lets.length = 0) || (basisLit s g && actSizesB s && decide (0 < s.kdim)))

/-- Both signs of every factor. -/
def allLets (fac : List ℕ) : List LetC :=
  (List.range fac.length).flatMap fun i => [(i, true), (i, false)]

/-- **The map test of a listed map** `k : X → Y` as identities (Section 43, intertwiners): the
projections of the two letter lists fix it, and it intertwines the actions of the basis of the reference
on the first and on the last letter. -/
def rdIds (V : LTab) (X Y : List ℕ) (k : ℕ) : List (List MTok × List MTok) :=
  [teq (tcomp (LTab.tslot X Y k) (V.tid Y)) (LTab.tslot X Y k),
    teq (tcomp (V.tid X) (LTab.tslot X Y k)) (LTab.tslot X Y k)] ++
  (List.range V.kd).flatMap fun i =>
    [teq (tcomp (X, X, V.lactT X i) (LTab.tslot X Y k)) (tcomp (LTab.tslot X Y k) (Y, Y, V.lactT Y i)),
      teq (tcomp (X, X, V.ractT X i) (LTab.tslot X Y k)) (tcomp (LTab.tslot X Y k) (Y, Y, V.ractT Y i))]

/-- **The listed maps of a grading part** with their letter lists: the two cups of every grading letter,
the presenting maps of its wraps, and for every rule the presenting map of `B_r` and the isometry `R`. -/
def slotsG (s : Shape) (g : GPart) : List (List ℕ × List ℕ × ℕ) :=
  ((List.range g.lets.length).flatMap fun li =>
    [([0], [lSb (g.lets.getD li default), lS (g.lets.getD li default)], (g.lets.getD li default).2.2.1.1),
      ([0], [lS (g.lets.getD li default), lSb (g.lets.getD li default)], (g.lets.getD li default).2.2.2)] ++
    g.wraps.flatMap fun w =>
      if w.1 = li then w.2.2.map fun x => (wrapL (g.lets.getD li default) [w.2.1], x.1, x.2) else []) ++
  g.rules.flatMap fun r =>
    r.2.1.2.map (fun x => (r.2.1.1, x.1, x.2)) ++
    [((strandOf (ltabOf s g) g.lets (rLhs g.fac r.1)).1,
        r.2.1.1 ++ (strandOf (ltabOf s g) g.lets (rRhs r.1)).1, r.2.2.1)]

/-- The presentations of a grading part have summands and their words are nonempty, and the letters of the
objects `B_r` are codes of the letter table; the words of the generators of the whole category are nonempty,
and the symmetric letters are letters of the shape. -/
def wordsOK (s : Shape) (g : GPart) : Bool :=
  decide (s.nsym ≤ s.dims.length) &&
  g.wraps.all (fun w => decide (0 < w.2.2.length) && w.2.2.all fun x => decide (0 < x.1.length)) &&
  g.rules.all (fun x => decide (0 < x.2.1.1.length ∧ 0 < x.2.1.2.length) &&
    x.2.1.2.all (fun y => decide (0 < y.1.length)) && x.2.1.1.all fun c => decide (c ≤ nO s g)) &&
  s.catGens.all (fun e => decide (0 < e.1.length ∧ 0 < e.2.1.length))

/-- **The further conditions of a grading part with grading letters**: a grading letter entry for both signs
of every factor, the conditions on the words (`wordsOK`), and the map tests of the listed maps of the
grading part among the further identities of the shape. -/
def gpExtra (s : Shape) (g : GPart) : Bool :=
  decide (g.lets.length = 0) ||
    ((allLets g.fac).all (fun a => g.lets.any fun ℓ => decide (ℓ.1 = a)) && wordsOK s g &&
      (slotsG s g).all fun x => (rdIds (ltabOf s g) x.1 x.2.1 x.2.2).all fun e => memE e s.extra)

/-! ### Answers and bridges -/

/-- The string of label exponents: for each factor in order the run of its letter, positive or negative. -/
def ansStr (fac : List ℕ) (exps : List ℤ) : List LetC :=
  (List.range fac.length).flatMap fun i =>
    List.replicate (exps.getD i 0).natAbs (i, decide (0 ≤ exps.getD i 0))

/-- The embedding `e_Z : Z → A_Z v_Z` of an answer entry. -/
def ansE (V : LTab) (lets : List GLetC) (fac : List ℕ) (a : AnsC) : TM :=
  LTab.tslot a.1 (a.2.2.1.1 ++ (strandOf V lets (ansStr fac a.2.1)).1) a.2.2.2.1

/-- The combinatorial conditions of an answer entry: the letter list of the input object nonempty with codes at
most `n`, the words of the summands of `A_Z` letters of the shape, the letters of `A_Z` codes at most `n`, the
words are nonempty, `A_Z` has summands, and negative exponents occur only at infinite factors. -/
def ansComb (s : Shape) (n : ℕ) (fac : List ℕ) (a : AnsC) : Bool :=
  decide (0 < a.1.length ∧ 0 < a.2.2.1.1.length ∧ 0 < a.2.2.1.2.length) &&
    a.1.all (fun c => decide (c ≤ n)) &&
    a.2.2.1.1.all (fun c => decide (c ≤ n)) &&
    a.2.2.1.2.all (fun x => decide (0 < x.1.length) && x.1.all fun c => decide (c ≤ s.dims.length)) &&
    (List.range fac.length).all fun i => decide (a.2.1.getD i 0 < 0 → ordAt fac i = 0)

/-- **The identities of an answer entry** (Section 44): `A_Z` presented, `e_Z ≫ e_Z^† = c_Z`, the inverse
scalar, and the map tests of the presenting maps of `A_Z` and of `e_Z`. -/
def ansIds (V : LTab) (lets : List GLetC) (fac : List ℕ) (a : AnsC) : List (List MTok × List MTok) :=
  [sumId V a.2.2.1.1 (presJ a.2.2.1),
    teq (tcomp (ansE V lets fac a) (tadj (ansE V lets fac a))) (tsmul a.2.2.2.2.1 (V.tid a.1)),
    invId a.2.2.2.2.1 a.2.2.2.2.2] ++
  a.2.2.1.2.flatMap (fun x => rdIds V a.2.2.1.1 x.1 x.2) ++
  rdIds V a.1 (a.2.2.1.1 ++ (strandOf V lets (ansStr fac a.2.1)).1) a.2.2.2.1

/-- **The memberships of an answer entry** (Section 44): the blocks of the range projection of `A_Z`, and,
checking the projections, the bent range projection of `e_Z` at the string of the label, read in every
block. -/
def ansMems (V : LTab) (lets : List GLetC) (W : List WrapC) (fac : List ℕ) (a : AnsC) :
    List (List ℕ × List ℕ × List MTok) :=
  blockMems (presJ a.2.2.1) ++
    memsOf (presJ a.2.2.1) (pairsT V (presJ a.2.2.1) (pvT V lets W (ansStr fac a.2.1)))
      (bendT V (strandOf V lets (ansStr fac a.2.1)) a.2.2.1.1
        (tcomp (tadj (ansE V lets fac a)) (ansE V lets fac a)))

/-- The isometry `a_i : 1 → D_i D'_i` of a bridge entry. -/
def brgA (b : BrgC) : TM := LTab.tslot [0] [b.2.2.1.1, b.2.2.1.2] b.2.2.2

/-- The projection `e_i = a_i a_i^†` of a bridge entry. -/
def brgE (b : BrgC) : TM := tcomp (brgA b) (tadj (brgA b))

/-- The projection acting on the left of a letter list. -/
def eLeft (V : LTab) (b : BrgC) (l : List ℕ) : TM := tcomp (tcomp (tadj (V.tlam l)) (V.twr (brgE b) l)) (V.tlam l)

/-- The projection acting on the right of a letter list. -/
def eRight (V : LTab) (b : BrgC) (l : List ℕ) : TM := tcomp (tcomp (tadj (V.trho l)) (V.twl l (brgE b))) (V.trho l)

/-- **The identities of the bridges** (Section 44): the map tests of the `a_i`, the supports of `D_i` and `D'_i`,
and the projections `e_i` orthogonal and summing to one. -/
def brgIds (V : LTab) (brg : List BrgC) : List (List MTok × List MTok) :=
  brg.flatMap (fun b => rdIds V [0] [b.2.2.1.1, b.2.2.1.2] b.2.2.2 ++
    [teq (eLeft V b [b.2.2.1.1]) (V.tid [b.2.2.1.1]), teq (eRight V b [b.2.2.1.2]) (V.tid [b.2.2.1.2])]) ++
  ((List.range brg.length).flatMap fun i => (List.range brg.length).flatMap fun j =>
    if i = j then [] else [zeroId (tcomp (brgE (brg.getD i default)) (brgE (brg.getD j default)))]) ++
  [(sumTerms (brg.map fun b => (brgE b).2.2), (V.tid [0]).2.2)]

/-- The combinatorial conditions of the bridges: the chosen index of a component is an index whose chosen
index is itself, and the bridges are codes at most `n`, the code `0` an empty bridge (Section 44: an empty bridge
is allowed). -/
def brgComb (n : ℕ) (brg : List BrgC) : Bool :=
  brg.all fun b => decide (b.2.1 < brg.length ∧ (brg.getD b.2.1 default).2.1 = b.2.1 ∧
    b.2.2.1.1 ≤ n ∧ b.2.2.1.2 ≤ n)

/-- The facts of the letter table used by the answers and bridges: the basis slots are the unit columns, the
action slots have the sizes of their letters, the reference is nonzero, the symmetric letters are letters of
the shape and the words of the generators of the whole category are nonempty. -/
def envOK (s : Shape) (g : GPart) : Bool :=
  basisLit s g && actSizesB s && decide (0 < s.kdim) && decide (s.nsym ≤ s.dims.length) &&
    s.catGens.all (fun e => decide (0 < e.1.length ∧ 0 < e.2.1.length))

/-- **The test of the answers and the bridges** (Section 44). -/
def gpIn (s : Shape) (g : GPart) : Bool :=
  (decide (g.ans = [] ∧ g.brg = []) || envOK s g) &&
  g.ans.all (fun a => ansComb s (nO s g) g.fac a &&
    (ansIds (ltabOf s g) g.lets g.fac a).all (fun e => memE e s.extra) &&
    (ansMems (ltabOf s g) g.lets g.wraps g.fac a).all (witnessed s g)) &&
  (decide (g.brg = []) ||
    (brgComb (nO s g) g.brg && (brgIds (ltabOf s g) g.brg).all fun e => memE e s.extra))

/-- **The test of a grading part** against a shape: the combinatorial conditions, every required identity
among the further identities of the shape, every required membership among the requests, the further
conditions `gpExtra`, and the test of the answers and bridges `gpIn`. -/
def gpOK (s : Shape) (g : GPart) : Bool :=
  combOK s g && (reqIds s g).all (fun e => memE e s.extra) && (reqMems s g).all (witnessed s g) &&
    gpExtra s g && gpIn s g

end SymPlGH.Decision.Compile.Bal.Graded
