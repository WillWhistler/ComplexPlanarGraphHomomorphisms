module

public import SymPlGH.Decision.Compile.Bal.Graded.Checks
public import SymPlGH.Decision.Spaces.Graded.GCut

/-!
# The forms of the reductions, the input letters, the cuts and the decoding

Section 44. The token forms read by the reading lemmas of
the grading part, beside the forms of `Checks`:

* the presented wraps of right-nested words (`wpj_cons`) and the memberships and products of listed forms
  (`mem_memsOf`, `mem_pairsT`);
* the annotated steps of a reduction and the code list of its steps (`codesOf`, `pathT_cons`, `annot_codesOf`);
* the cuts of the bridges (Section 44): the joining, the insertion of `a_j` at a join, all inner insertions, the
  right-nested words read through their letters and the blocks (`appLT`, `insT`, `JT`, `phiWC`, `listcT`,
  `tildeLT`, `tildeT`), with the inner indices of a path (`pathIdx`) and the codes of leaves (`optCode`);
* the words of input letters (Section 44): their strings, presented objects, normal shapes and answer tests (`nsL`,
  `noL`, `noJ`, `wrapOT`, `sigmaNT`, `nmapT`, `conjT`, `ansTestOf`, `blockTestsT`, `compTestsT`, `cutsCovered`);
* the insertion of the bridges at the two ends and unbending along a strand (`ambGT`, `ubT`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC

/-! ### Products and memberships of listed forms -/

/-- The membership form of `tA`, `tB` and `f` lies in the list `memsOf LA LB f` when `tA ∈ LA` and
    `tB ∈ LB`. -/
theorem mem_memsOf {LA LB : List TM} {f tA tB : TM} (hA : tA ∈ LA) (hB : tB ∈ LB) :
    memOf tA tB f ∈ memsOf LA LB f :=
  List.mem_flatMap.2 ⟨tA, hA, List.mem_map.2 ⟨tB, hB, rfl⟩⟩

/-- The tensor form of `tA` and `tB` lies in `pairsT V LA LB` when `tA ∈ LA` and `tB ∈ LB`. -/
theorem mem_pairsT {V : LTab} {LA LB : List TM} {tA tB : TM} (hA : tA ∈ LA) (hB : tB ∈ LB) :
    V.ttens tA tB ∈ pairsT V LA LB :=
  List.mem_flatMap.2 ⟨tA, hA, List.mem_map.2 ⟨tB, hB, rfl⟩⟩

/-- The right fold of the wrap step over a nonempty list gives the wrap form of the list. -/
theorem wpj_foldr (V : LTab) (ℓ : GLetC) (W : List WrapC) (li : ℕ) :
    ∀ l : List ℕ, l ≠ [] → l.foldr (wpStep V ℓ W li) none = some (wpj V ℓ W li l, l)
  | [], h => absurd rfl h
  | [c], _ => rfl
  | c :: d :: l, _ => by
    have ih := wpj_foldr V ℓ W li (d :: l) (by simp)
    have e : wpj V ℓ W li (c :: d :: l) = (jW ℓ W li c).flatMap fun t => (wpj V ℓ W li (d :: l)).map fun t' =>
        tcomp (tadj (muT V ℓ [c] (d :: l))) (V.ttens t t') := by
      unfold wpj; rw [List.foldr_cons, ih]; rfl
    rw [List.foldr_cons, ih, e]; rfl

/-- The wrap forms of `c :: l`, for nonempty `l`, are the tensors of the wrap forms of `c` with
    those of `l`. -/
theorem wpj_cons (V : LTab) (ℓ : GLetC) (W : List WrapC) (li c : ℕ) {l : List ℕ} (hl : l ≠ []) :
    wpj V ℓ W li (c :: l) = (jW ℓ W li c).flatMap fun t => (wpj V ℓ W li l).map fun t' =>
      tcomp (tadj (muT V ℓ [c] l)) (V.ttens t t') := by
  unfold wpj; rw [List.foldr_cons, wpj_foldr V ℓ W li l hl]; rfl

section Reductions

/-! ### The annotated steps -/

/-- The left fold of the annotated step over a list of steps is the annotation of the steps. -/
theorem annot_foldl (fac : List ℕ) : ∀ (steps : List (ℕ × RuleC)) (w : List LetC)
    (L : List ((ℕ × RuleC) × List LetC)),
    steps.foldl (fun st kr => (applyAt fac st.1 kr.1 kr.2, st.2 ++ [(kr, st.1)])) (w, L) =
      ((annot fac steps w).1, L ++ (annot fac steps w).2)
  | [], w, L => by simp [annot]
  | kr :: rest, w, L => by
    unfold annot
    rw [List.foldl_cons, List.foldl_cons, annot_foldl fac rest _ (L ++ [(kr, w)]),
      annot_foldl fac rest _ ([] ++ [(kr, w)])]
    unfold annot
    simp

/-- Annotating a reduction with a first step `(k, r)` annotates the rest from the string after that
    step. -/
theorem annot_cons (fac : List ℕ) (k : ℕ) (r : RuleC) (rest : List (ℕ × RuleC)) (w : List LetC) :
    annot fac ((k, r) :: rest) w =
      ((annot fac rest (applyAt fac w k r)).1, ((k, r), w) :: (annot fac rest (applyAt fac w k r)).2) := by
  conv_lhs => unfold annot
  rw [List.foldl_cons, annot_foldl]
  rfl

/-- The forms of a reduction with a first step are the form of that step followed by the forms of
    the rest. -/
theorem pathT_cons (V : LTab) (lets : List GLetC) (W : List WrapC) (rules : List RulC) (fac : List ℕ)
    (k : ℕ) (r : RuleC) (rest : List (ℕ × RuleC)) (w : List LetC) :
    pathT V lets W rules fac ((k, r) :: rest) w =
      pathStep V lets W rules fac ((k, r), w) (pathT V lets W rules fac rest (applyAt fac w k r)) := by
  unfold pathT
  rw [annot_cons]
  rfl

/-! ### Reductions -/

variable {Φ : Factors}

/-- The code list of the steps of a reduction: position and rule code. -/
def codesOf : {w : List (GLetter Φ.n)} → SPath Φ w → List (ℕ × RuleC)
  | _, .done _ => []
  | _, .step sd rest => (sd.p.length, cr Φ sd.r) :: codesOf rest

/-- Applying the coded rule of a step at its position to the coded string gives the coded output of
    the step. -/
theorem StepD.applyAt_eq (fac : List ℕ) (hΦ : FactorsC.fac Φ = fac) {w : List (GLetter Φ.n)} (sd : StepD Φ w) :
    applyAt fac (w.map (cl Φ)) sd.p.length (cr Φ sd.r) = sd.out.map (cl Φ) := by
  obtain ⟨p, q, r, h, rfl⟩ := sd
  subst hΦ
  unfold applyAt StepD.out
  rw [rLhs_cr, rRhs_cr]
  simp only [List.map_append]
  rw [show p.length = (p.map (cl Φ)).length by simp, List.take_left, ← List.drop_drop, List.drop_left,
    List.drop_left]
  simp

/-- Annotating the step codes of a reduction path ends at the coded final string of the path. -/
theorem annot_codesOf (fac : List ℕ) (hΦ : FactorsC.fac Φ = fac) : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
    (annot fac (codesOf P) (w.map (cl Φ))).1 = P.last.map (cl Φ)
  | _, .done _ => rfl
  | _, .step sd rest => by
    show (annot fac ((sd.p.length, cr Φ sd.r) :: codesOf rest) _).1 = _
    rw [annot_cons, StepD.applyAt_eq fac hΦ sd]
    exact annot_codesOf fac hΦ rest

end Reductions

/-! ### The cuts -/

section Forms

variable (V : LTab) (brg : List BrgC)

/-- The code of `D'_i`. -/
def dPC (i : ℕ) : ℕ := (brg.getD i default).2.2.1.2

/-- The code of `D_k`. -/
def dC (k : ℕ) : ℕ := (brg.getD k default).2.2.1.1

/-- The letter list of the reading of a list of letters, nested to the right: the codes, then the unit. -/
def rlC (w : List ℕ) : List ℕ := w ++ [0]

/-- The letter list of `L(w) = D'_i w D_k`. -/
def loC (w : List ℕ) (i k : ℕ) : List ℕ := [dPC brg i] ++ (rlC w ++ [dC brg k])

/-- **The joining of the readings of two letter lists** (`Cut.appL`). -/
def appLT : List ℕ → List ℕ → TM
  | [], w' => V.tlam (rlC w')
  | c :: w, w' => tcomp (V.tassoc [c] (rlC w) (rlC w')) (V.twl [c] (appLT w w'))

/-- **The insertion `b` of `a_j` at the join** of two letter lists (`Cut.ins`). -/
def insT (w w' : List ℕ) (i j k : ℕ) : TM :=
  tcomp (V.twl [dPC brg i] (V.twr (tadj (appLT V w w')) [dC brg k]))
    (tcomp (V.twl [dPC brg i] (V.tassoc (rlC w) (rlC w') [dC brg k]))
      (tcomp (V.tassoc [dPC brg i] (rlC w) (rlC w' ++ [dC brg k]))
        (tcomp (V.twl ([dPC brg i] ++ rlC w)
            (tcomp (tadj (V.tlam (rlC w' ++ [dC brg k])))
              (tcomp (V.twr (brgA (brg.getD j default)) (rlC w' ++ [dC brg k]))
                (V.tassoc [dC brg j] [dPC brg j] (rlC w' ++ [dC brg k])))))
          (tcomp (V.tassoc ([dPC brg i] ++ rlC w) [dC brg j] ([dPC brg j] ++ (rlC w' ++ [dC brg k])))
            (V.twr (V.tassoc [dPC brg i] (rlC w) [dC brg j]) ([dPC brg j] ++ (rlC w' ++ [dC brg k])))))))

/-- **All inner insertions along a path** (`Cut.J`), the path given by its inner indices. -/
def JT : List ℕ → ℕ → ℕ → List ℕ → TM
  | [], i, k, _ => V.tid (loC brg [] i k)
  | [c], i, k, _ => V.tid (loC brg [c] i k)
  | c :: c' :: w, i, k, p => tcomp (insT V brg [c] (c' :: w) i (p.headD 0) k)
      (V.twl (loC brg [c] i (p.headD 0)) (JT (c' :: w) (p.headD 0) k p.tail))

/-- The codes of the letters of the right-nested word of a code list, code `0` an empty leaf. -/
def fltC (l : List ℕ) : List ℕ := l.filter fun c => c ≠ 0

/-- A leaf of a right-nested word read through its letters: the identity of the unit for an empty leaf, the
inverse right unitor for a letter. -/
def phiLeaf (c : ℕ) : TM := if c = 0 then V.tid [0] else tadj (V.trho [c])

/-- **The right-nested word of a code list read through its letters** (`Cut.phiW` of `rnest`). -/
def phiWC : List ℕ → TM
  | [] => V.tid [0]
  | [c] => phiLeaf V c
  | c :: c' :: l => tcomp (V.ttens (phiLeaf V c) (phiWC (c' :: l))) (appLT V (fltC [c]) (fltC (c' :: l)))

/-- **A map read through the letters of its words** (`Cut.listc`), the words given by code lists. -/
def listcT (lX lY : List ℕ) (f : TM) : TM := tcomp (tadj (phiWC V lX)) (tcomp f (phiWC V lY))

/-- **The block** `J_Y L(f) J_X^*` of a map between the readings of two letter lists at two paths
(`Cut.tildeL`). -/
def tildeLT (wX wY : List ℕ) (i k : ℕ) (p q : List ℕ) (F : TM) : TM :=
  tcomp (tadj (JT V brg wX i k p)) (tcomp (V.twl [dPC brg i] (V.twr F [dC brg k])) (JT V brg wY i k q))

/-- **The block of a map between the words of two code lists** (`Cut.tilde`). -/
def tildeT (lX lY : List ℕ) (i k : ℕ) (p q : List ℕ) (f : TM) : TM :=
  tildeLT V brg (fltC lX) (fltC lY) i k p q (listcT V lX lY f)

end Forms

/-! ### The inner indices of a path -/

section Paths

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The inner indices of a path. -/
def pathIdx {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} (br : Bridges d Ro Do) (idx : br.I → ℕ) :
    ∀ {w : List (Λo ⊕ κo)} {i k : br.I}, Spaces.Graded.Cut.Paths br w i k → List ℕ
  | [], _, _, _ => []
  | [_], _, _, _ => []
  | _ :: _ :: _, _, _, ⟨j, q⟩ => idx j :: pathIdx br idx q

end Paths

/-! ### The codes of the leaves of right-nested words -/

/-- The code of a leaf, `0` for an empty leaf. -/
def optCode {α : Type} (c : α → ℕ) (o : Option α) : ℕ := o.elim 0 c

/-- The flat code list of the code of a leaf is the coded flat word of the leaf. -/
theorem fltC_leaf {Λo κo : Type} {c : Λo ⊕ κo → ℕ} (hc : ∀ x, c x ≠ 0) (o : Option (Λo ⊕ κo)) :
    fltC [optCode c o] = (Spaces.Graded.Cut.flatW (leafO o)).map c := by
  cases o with
  | none => simp [fltC, optCode, leafO, Spaces.Graded.Cut.flatW]
  | some x => simp [fltC, optCode, leafO, Spaces.Graded.Cut.flatW, hc x]

/-- The codes of the letters of a right-nested word of leaves. -/
theorem fltC_codes {Λo κo : Type} {c : Λo ⊕ κo → ℕ} (hc : ∀ x, c x ≠ 0) : ∀ l : List (Option (Λo ⊕ κo)),
    fltC (l.map (optCode c)) = (Spaces.Graded.Cut.flatW (rnest l)).map c
  | [] => rfl
  | [o] => fltC_leaf hc o
  | o :: o' :: l => by
    have ih := fltC_codes hc (o' :: l)
    show fltC ([optCode c o] ++ (o' :: l).map (optCode c)) =
      (Spaces.Graded.Cut.flatW (leafO o) ++ Spaces.Graded.Cut.flatW (rnest (o' :: l))).map c
    rw [List.map_append, ← fltC_leaf hc o, ← ih]
    simp only [fltC, List.filter_append]

/-! ### The words of input letters -/

section Forms

variable (V : LTab) (lets : List GLetC) (W : List WrapC) (rules : List RulC) (fac : List ℕ) (ans : List AnsC)

/-- The entry of an index. -/
def entOf (e : ℕ) : AnsC := ans.getD e default

/-- The string of the label of an entry. -/
def entStr (e : ℕ) : List LetC := ansStr fac (entOf ans e).2.1

/-- **The string of a word of input letters.** -/
def nsL (es : List ℕ) : List LetC := es.flatMap (entStr fac ans)

/-- **The letter list of the presented object of a word of input letters** (`nobj`): `A_Z`, then the wrap of the
rest through the string of the first letter. -/
def noL : List ℕ → List ℕ
  | [] => [0]
  | [e] => (entOf ans e).2.2.1.1
  | e :: e' :: es => (entOf ans e).2.2.1.1 ++
      ((strandOf V lets (entStr fac ans e)).1 ++ (noL (e' :: es) ++ (strandOf V lets (entStr fac ans e)).2.1))

/-- **The presenting maps of the summands of the presented object of a word of input letters.** -/
def noJ : List ℕ → List TM
  | [] => [V.tid [0]]
  | [e] => presJ (entOf ans e).2.2.1
  | e :: e' :: es => pairsT V (presJ (entOf ans e).2.2.1) (wrS V lets W (entStr fac ans e) (noJ (e' :: es)))

/-- **The slide of a wrap** `V_x (A Y) → (V_x (A V̄_x)) (V_x Y)` (`GStrand.wrapO A 𝟙`). -/
def wrapOT (x : List LetC) (lA lY : List ℕ) : TM :=
  let S := strandOf V lets x
  tcomp (V.twl S.1 (V.tid (lA ++ lY)))
    (tcomp (V.tassoc S.1 lA lY) (tcomp (V.twr (slideT V S lA) lY) (V.tassoc (S.1 ++ (lA ++ S.2.1)) S.1 lY)))

/-- **The normal shape of a product** `(A x)(A' x') → (A F_x(A')) (x x')` (`sigmaN`). -/
def sigmaNT (lA lA' : List ℕ) (x x' : List LetC) : TM :=
  let S := strandOf V lets x
  let S' := strandOf V lets x'
  tcomp (V.tassoc lA S.1 (lA' ++ S'.1))
    (tcomp (V.twl lA (wrapOT V lets x lA' S'.1))
      (tcomp (V.tassoc lA (S.1 ++ (lA' ++ S.2.1)) (S.1 ++ S'.1))
        (V.twl (lA ++ (S.1 ++ (lA' ++ S.2.1))) (tadj (splitE V lets x x')))))

/-- **The normal shape of a word of input letters** (`nmap`): the embeddings `e_Z` and the normal shapes of the
products, nested to the right. -/
def nmapT : List ℕ → TM
  | [] => V.tid [0]
  | [e] => ansE V lets fac (entOf ans e)
  | e :: e' :: es => tcomp (V.ttens (ansE V lets fac (entOf ans e)) (nmapT (e' :: es)))
      (sigmaNT V lets (entOf ans e).2.2.1.1 (noL V lets fac ans (e' :: es)) (entStr fac ans e) (nsL fac ans (e' :: es)))

/-- **The conjugate of a normal form by two reductions** (`conjLM`): `(A M) w' → A x → B y → (B L) w'`. -/
def conjT (lA lB : List ℕ) (Mt Lt : TM × List TM × List ℕ) (vw : List ℕ) (F : TM) : TM :=
  tcomp (V.tassoc lA Mt.2.2 vw)
    (tcomp (V.twl lA (tadj Mt.1)) (tcomp F (tcomp (V.twl lB Lt.1) (V.tassoc lB Lt.2.2 vw))))

/-- **The answer test of a map between two words of input letters** (Section 44): the memberships to witness and
the identities to hold. At equal irreducible strings of the first-rule procedure, the bent conjugate of the normal
form by the two complete reductions, read in every block of the presentations; at unequal strings, the identity
`f + f = f` saying that the map is zero. -/
def ansTestOf (eX eY : List ℕ) (f : TM) :
    List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok) :=
  let x := nsL fac ans eX
  let y := nsL fac ans eY
  let rx := reducePath fac x
  let ry := reducePath fac y
  if rx.2 = ry.2 then
    let Mt := pathT V lets W rules fac rx.1 x
    let Lt := pathT V lets W rules fac ry.1 y
    let S := strandOf V lets rx.2
    let nf := tcomp (tadj (nmapT V lets fac ans eX)) (tcomp f (nmapT V lets fac ans eY))
    (memsOf (pairsT V (noJ V lets W fac ans eX) Mt.2.1)
      (pairsT V (pairsT V (noJ V lets W fac ans eY) Lt.2.1) (pvT V lets W rx.2))
      (bendT V S (noL V lets fac ans eX ++ Mt.2.2)
        (conjT V (noL V lets fac ans eX) (noL V lets fac ans eY) Mt Lt S.1 nf)), [])
  else ([], [zeroId f])

/-! ### The blocks of a map and the comparisons -/

variable (brg : List BrgC)

/-- The entry of the input letter with a given letter list (the first one). -/
def cutEnt (l : List ℕ) : ℕ := ans.findIdx fun a => decide (a.1 = l)

/-- **The entries of the input letters along a path** (Section 44): the cut letters `L(x) = D'_i x D_k` of the letters
of the word, or the empty path. -/
def pathEnts : List ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], i, k, _ => [cutEnt ans (loC brg [] i k)]
  | [c], i, k, _ => [cutEnt ans (loC brg [c] i k)]
  | c :: c' :: w, i, k, p => cutEnt ans (loC brg [c] i (p.headD 0)) :: pathEnts (c' :: w) (p.headD 0) k p.tail

/-- The inner indices of all paths of a word of `n` letters through `nb` bridge indices. -/
def allPaths (nb : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[]]
  | n + 2 => (List.range nb).flatMap fun j => (allPaths nb (n + 1)).map (j :: ·)

/-- **The answer tests of the blocks of a map** between the words of two code lists (Section 44: for each
path block of an original specified map, `f̃ = J_Y L(f) J_X^*`): every pair of outer indices and of paths. -/
def blockTestsT (lX lY : List ℕ) (f : TM) :
    List (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) :=
  (List.range brg.length).flatMap fun i => (List.range brg.length).flatMap fun k =>
    (allPaths brg.length (fltC lX).length).flatMap fun p => (allPaths brg.length (fltC lY).length).map fun q =>
      ansTestOf V lets W rules fac ans (pathEnts ans brg (fltC lX) i k p) (pathEnts ans brg (fltC lY) i k q)
        (tildeT V brg lX lY i k p q f)

/-- **The answer tests of the comparisons** (Section 44: for adjacent letters the test is `b b^*`, and for
adjacent letters or empty paths with at least one empty path it is `b` itself), at the letters with the codes
`cs` and all indices. -/
def compTestsT (cs : List ℕ) :
    List (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) :=
  let I := List.range brg.length
  (cs.flatMap fun c => cs.flatMap fun c' => I.flatMap fun i => I.flatMap fun j => I.map fun k =>
    ansTestOf V lets W rules fac ans [cutEnt ans (loC brg [c] i j), cutEnt ans (loC brg [c'] j k)]
      [cutEnt ans (loC brg [c] i j), cutEnt ans (loC brg [c'] j k)]
      (tcomp (tadj (insT V brg [c] [c'] i j k)) (insT V brg [c] [c'] i j k))) ++
  (cs.flatMap fun c => I.flatMap fun i => I.flatMap fun k =>
    [ansTestOf V lets W rules fac ans [cutEnt ans (loC brg [c] i k)]
      [cutEnt ans (loC brg [] i i), cutEnt ans (loC brg [c] i k)] (insT V brg [] [c] i i k),
    ansTestOf V lets W rules fac ans [cutEnt ans (loC brg [c] i k)]
      [cutEnt ans (loC brg [c] i k), cutEnt ans (loC brg [] k k)] (insT V brg [c] [] i k k)]) ++
  I.map fun i => ansTestOf V lets W rules fac ans [cutEnt ans (loC brg [] i i)]
    [cutEnt ans (loC brg [] i i), cutEnt ans (loC brg [] i i)] (insT V brg [] [] i i i)

/-- **Every cut letter has an input letter**: the letters with the codes `cs` at all pairs of indices, and the empty
paths. -/
def cutsCovered (cs : List ℕ) : Bool :=
  let I := List.range brg.length
  (cs.all fun c => I.all fun i => I.all fun k => decide (cutEnt ans (loC brg [c] i k) < ans.length)) &&
    I.all fun i => I.all fun k => decide (cutEnt ans (loC brg [] i k) < ans.length)

end Forms

/-! ### The decoding -/

section Forms

variable (V : LTab)

/-- **The insertion of `a_i` and `a_k` at the two ends** (`Cut.ambG`) on an object with letter list `lX`. -/
def ambGT (brg : List BrgC) (i k : ℕ) (lX : List ℕ) : TM :=
  tcomp (tadj (V.tlam lX)) (tcomp (V.twr (brgA (brg.getD i default)) lX)
    (tcomp (V.twl ([dC brg i] ++ [dPC brg i]) (tcomp (tadj (V.trho lX)) (V.twl lX (brgA (brg.getD k default)))))
      (tcomp (V.tassoc [dC brg i] [dPC brg i] (lX ++ ([dC brg k] ++ [dPC brg k])))
        (tcomp (V.twl [dC brg i] (V.twl [dPC brg i] (V.tassoc lX [dC brg k] [dPC brg k])))
          (V.twl [dC brg i] (V.tassoc [dPC brg i] (lX ++ [dC brg k]) [dPC brg k]))))))

/-- **Unbending along a strand** (`GStrand.unbend`) of a map into `B (V V̄)`: the letter lists of `B`, `V` and `V̄`
and the form of the evaluation. -/
def ubT (h : TM) (lB lV lVb : List ℕ) (ev : TM) : TM :=
  tcomp (V.twr h lV) (tcomp (V.tassoc lB (lV ++ lVb) lV)
    (V.twl lB (tcomp (V.tassoc lV lVb lV) (tcomp (V.twl lV ev) (V.trho lV)))))

end Forms

end SymPlGH.Decision.Compile.Bal.Graded
