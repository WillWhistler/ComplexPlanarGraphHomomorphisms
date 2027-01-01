module

public import SymPlGH.Even.Direct.TermRouteAtoms

/-!
# The laws of the term tables of the word nodes at the route

Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4, at
the typed datum, read at the lifts (Lemma 13.25).

At every word node of the walk, read at a token, the data of the node (`TermNodeFacts`) give the two terms of the node
at
the tuples of the domain. The labels of the term segment at a tuple are, in the order of the tokens, the labels of the
atoms of the two terms at the tuple (`termLabels_align`), and the atoms of the segment those of the two terms at the
reference tuple (`allAtoms_align`). So the readings of the atoms of a word node, placed after the word tables, the
island cores and the legs, satisfy the hypotheses `TermAt` of `TermRouteAtoms` for both terms (`termAt_in`,
`termAt_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, 𝔻 x (z₀ x))
  (hall : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)

set_option quotPrecheck false in
/-- The atoms of the tokens at the reference tuple. -/
local notation "PB" => fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p

set_option quotPrecheck false in
/-- The token positions. -/
local notation "NT" => fun x => (rangeTP.run x).length

set_option quotPrecheck false in
/-- The word nodes. -/
local notation "WD" => fun x p => wordP.run (x, p)

include htab hlens hz0 hD0 in
/-- **The number of the labels of a word node at a tuple of the domain is the number of its atoms.** -/
theorem length_termLabAt_node {x : Context} {p : ℕ} {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) :
    (termLabAt T readers hreaders untyped hun slotVal visP tabP lensP memLabProgram x (List.ofFn z) p).length =
      ((PB) x p).2.1.length + ((PB) x p).2.2.length := by
  rw [length_termLabAt]
  dsimp only
  rw [hz0 x, termPbAt_node lo tl loT hτ untyped hcount hun htab hf hz,
    termPbAt_node lo tl loT hτ untyped hcount hun htab hf (hD0 x)]
  obtain ⟨e₁, e₂⟩ := atoms_node_eq lo tl loT hτ untyped hcount hun htab hlens hf (hD0 x) hz
  rw [e₁, e₂]

include htab hlens hz0 hD0 hall in
/-- The lengths of the labels of the tokens before a word node at a tuple of the domain. -/
theorem sum_length_termLabAt {x : Context} {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) {p : ℕ}
    (hp : p ≤ (rangeTP.run x).length) :
    ((List.range p).map fun i => (if wordP.run (x, i) then
        termLabAt T readers hreaders untyped hun slotVal visP tabP lensP memLabProgram x (List.ofFn z) i else []).length).sum
            =
      atomBase (WD) (PB) x p := by
  unfold atomBase
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  unfold atomCount
  by_cases hw : wordP.run (x, i) = true
  · obtain ⟨nd, hf⟩ := hall x i (by omega) hw
    simp only [hw, ↓reduceIte]
    exact length_termLabAt_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P
      slotVal memLabProgram htab hlens z₀ hz0 hD0 hf hz
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, List.length_nil]

include htab hlens hr hz0 hD0 hall in
/-- **The labels of the segment at a tuple of the domain are the labels of the atoms of the word nodes there**, in the
order of the tokens. -/
theorem termLabels_align {x : Context} {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) {p : ℕ}
    (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true) {j : ℕ}
    (hj : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length) :
    (termLabels T readers hreaders untyped hun slotVal rangeTP wordP visP tabP lensP memLabProgram x (List.ofFn z)).getD
        (atomBase (WD) (PB) x p + j) dflt =
      (termLabAt T readers hreaders untyped hun slotVal visP tabP lensP memLabProgram x (List.ofFn z) p).getD j dflt := by
  obtain ⟨nd, hf⟩ := hall x p hp hw
  have hl := length_termLabAt_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
    z0P slotVal memLabProgram htab hlens z₀ hz0 hD0 hf hz
  unfold termLabels
  rw [hr x, ← sum_length_termLabAt lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
    rangeTP wordP z0P slotVal memLabProgram htab hlens z₀ hz0 hD0 hall hz hp.le]
  rw [getD_flatMap_range_blocks (fun i => if wordP.run (x, i) then
      termLabAt T readers hreaders untyped hun slotVal visP tabP lensP memLabProgram x (List.ofFn z) i else []) hp
    (by simp only [hw, ↓reduceIte]; omega) dflt]
  simp only [hw, ↓reduceIte]

/-- **The atoms of the segment are the atoms of the word nodes at the reference tuple**, in the order of the tokens. -/
theorem allAtoms_align {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {j : ℕ} (hj : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length) (d : PreAtom RT H) :
    (allAtoms (NT) (WD) (PB) x).getD (atomBase (WD) (PB) x p + j) d = (((PB) x p).2.1 ++ ((PB) x p).2.2).getD j d := by
  have e : atomCount (WD) (PB) x = fun i =>
      (if wordP.run (x, i) then ((PB) x i).2.1 ++ ((PB) x i).2.2 else []).length := funext fun i => by
    unfold atomCount
    split_ifs <;> simp
  unfold allAtoms atomBase
  rw [e]
  dsimp only
  rw [getD_flatMap_range_blocks (fun i => if wordP.run (x, i) then ((PB) x i).2.1 ++ ((PB) x i).2.2 else []) hp
    (by simp only [hw, ↓reduceIte, List.length_append]; omega) d]
  simp only [hw, ↓reduceIte]

/-- The atoms of a word node are atoms of the segment. -/
theorem atomBase_add_lt {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {j : ℕ} (hj : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length) :
    atomBase (WD) (PB) x p + j < (allAtoms (NT) (WD) (PB) x).length := by
  have e : atomCount (WD) (PB) x = fun i =>
      (if wordP.run (x, i) then ((PB) x i).2.1 ++ ((PB) x i).2.2 else []).length := funext fun i => by
    unfold atomCount
    split_ifs <;> simp
  unfold allAtoms atomBase
  rw [e, List.length_flatMap]
  dsimp only at hj ⊢
  obtain ⟨m, hm⟩ : ∃ m, (rangeTP.run x).length = p + 1 + m := ⟨_, (Nat.add_sub_cancel' hp).symm⟩
  rw [hm, List.range_add (n := p + 1) (m := m), List.map_append, List.sum_append, List.range_succ, List.map_append,
    List.sum_append]
  simp only [hw, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append]
  omega

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)

include htab hlens hr hz0 hD0 hall hmemP in
/-- **The label of the reading of an atom of a word node at a tuple of the domain** is the label of the atom of the two
terms of the node at the tuple, and its values the values of the atom. -/
theorem labelsRds_node {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) {j : ℕ}
    (hj : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length) :
    (∀ z, 𝔻 x z → labelsLab W K (FS) x
        ((labelsRds W K (FS) x).getD ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + j) (0, [])).1 z =
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs)
          (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z) ++
        labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs)
          (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z)).getD j dflt) ∧
      ((labelsRds W K (FS) x).getD ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + j) (0, [])).2 =
        atomValues slotVal (gs.map pairVal) ((((PB) x p).2.1 ++ ((PB) x p).2.2).getD j ((none, 0, false), 1, 1)).1.1 :=
            by
  have hjj := atomBase_add_lt untyped visP tabP lensP rangeTP wordP z0P hp hw hj
  have hR := labelsRds_term (W := W) (K := K) (FL := FL) (RS := RS) T readers hreaders untyped hun slotVal arity
    rangeTP wordP visP z0P tabP lensP memLabProgram (gs.map pairVal) dflt hr x hjj
  rw [← Nat.add_assoc] at hR
  rw [hR]
  refine ⟨fun z hz => ?_, ?_⟩
  · dsimp only
    rw [labelsLab_term T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
      (gs.map pairVal) dflt hr x hjj z, termSegment_lab,
      termLabels_align lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP
        z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall hz hp hw hj,
      termLabAt_node lo tl loT hτ untyped hcount hun htab slotVal memLabProgram hf hz]
    have hm : (fun d => memLabProgram.run (x, d)) = memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs :=
      funext (hmemP x)
    rw [hm]
  · dsimp only
    rw [allAtoms_align untyped visP tabP lensP rangeTP wordP z0P hp hw hj]

include htab hz0 hD0 in
/-- The atoms of a word node at the reference tuple are the atoms of its two terms there. -/
theorem termPb_node {x : Context} {p : ℕ} {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    (PB) x p = (nd.ρ, atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x)),
      atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x))) := by
  dsimp only
  rw [hz0 x]
  exact termPbAt_node lo tl loT hτ untyped hcount hun htab hf (hD0 x)

include htab hlens hr hz0 hD0 hall hmemP in
/-- **The input term of a word node satisfies the hypotheses `TermAt`**, read by the readings of its atoms. -/
theorem termAt_in {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    TermAt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x) (tabP.run x)
      (lensP.run x) slotVal pairVal gs (labelsLab W K (FS) x) (labelsRds W K (FS) x) dflt nd.σin (z₀ x)
      (leftLift T.σ nd.E.1 nd.ρ) nd.ρ ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  refine ⟨hD0 x, hf.noDupIn, hf.parIn, ?_, fun z hz j hj => ?_, fun j hj => ?_⟩
  · rw [← termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupIn _ (hD0 x)) (hf.letIn _ (hD0 x)),
      mul_inv_cancel_left]
  · have hj' : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by rw [hPB]; dsimp only; omega
    rw [(labelsRds_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP
      z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf hj').1 z hz]
    have hl : j < (labelsFrom T readers hreaders untyped hun slotVal
        (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs) (tabP.run x) (lensP.run x)
        (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z)).length := by
      rw [length_labelsFrom, (atoms_node_eq lo tl loT hτ untyped hcount hun htab hlens hf (hD0 x) hz).1]
      exact hj
    exact List.getD_append _ _ _ _ hl
  · have hj' : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by rw [hPB]; dsimp only; omega
    rw [(labelsRds_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP
      z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf hj').2, hPB]
    dsimp only
    rw [List.getD_append _ _ _ _ hj]

include htab hlens hr hz0 hD0 hall hmemP in
/-- **The output term of a word node satisfies the hypotheses `TermAt`**, read by the readings of its atoms after those
of the input. -/
theorem termAt_out {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    TermAt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x) (tabP.run x)
      (lensP.run x) slotVal pairVal gs (labelsLab W K (FS) x) (labelsRds W K (FS) x) dflt nd.σout (z₀ x)
      (leftLift T.σ nd.E.2.1 nd.ρ) nd.ρ
      ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + ((PB) x p).2.1.length) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  have hn : ((PB) x p).2.1.length =
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x))).length := by
    rw [hPB]
  refine ⟨hD0 x, hf.noDupOut, hf.parOut, ?_, fun z hz j hj => ?_, fun j hj => ?_⟩
  · rw [← termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupOut _ (hD0 x)) (hf.letOut _ (hD0 x)),
      mul_inv_cancel_left]
  · have hj' : ((PB) x p).2.1.length + j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by
      rw [hPB]; dsimp only; omega
    rw [Nat.add_assoc, (labelsRds_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
      rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf
      hj').1 z hz]
    have hl : (labelsFrom T readers hreaders untyped hun slotVal
        (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs) (tabP.run x) (lensP.run x)
        (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z)).length = ((PB) x p).2.1.length := by
      rw [length_labelsFrom, (atoms_node_eq lo tl loT hτ untyped hcount hun htab hlens hf (hD0 x) hz).1, hn]
    rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
  · have hj' : ((PB) x p).2.1.length + j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by
      rw [hPB]; dsimp only; omega
    rw [Nat.add_assoc, (labelsRds_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
      rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf
      hj').2, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, hPB]

variable {laws : RT.Laws} {M : MoritaLines RT laws}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine (T.lo l a))
  (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      (∀ r ∈ (nd.σin (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1)) ∧
        ∀ r ∈ (nd.σout (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1))

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE in
/-- **Every comb of the blocks of the word nodes is the comb of a term satisfying `TermAt`**, whose untyped letters at
the tuples of the domain are lines and whose references at the base tuple read nodes whose letters fit the sorts of the
start readers of their labels. -/
theorem blockComb_termAt {x : Context} {b : ℕ} {ρ : H} {as : List (TermEntry RT H)}
    (hb : BlockComb (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) b ρ as) :
    ∃ (σ' : (Fin (arity x) → Fin q) → DecoSel RT RT.Perms) (lam : H) (k₀ : ℕ),
      TermAt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x) (tabP.run x)
        (lensP.run x) slotVal pairVal gs (labelsLab W K (FS) x) (labelsRds W K (FS) x) dflt σ' (z₀ x) lam ρ k₀ ∧
      as = preEntries k₀ (atomsFrom T untyped (tabP.run x) (lensP.run x) lam (σ' (z₀ x))) ∧
      (∀ j < (atomsFrom T untyped (tabP.run x) (lensP.run x) lam (σ' (z₀ x))).length,
        k₀ + j < (labelsRds W K (FS) x).length) ∧
      (∀ z, 𝔻 x z → ∀ a ∈ TSel.letters (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
        (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (σ' z))), ∀ l,
          M.isLine (T.lo l a)) ∧
      ∀ r ∈ (σ' (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1) := by
  obtain ⟨p, k, hp, hk, rfl, hc⟩ := hb
  have hpN : p < (rangeTP.run x).length := by simpa [wordTermBlocks] using hp
  rw [getD_wordTermBlocks _ _ _ _ x hpN] at hk
  by_cases hw : wordP.run (x, p) = true
  swap
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hk
  simp only [hw, ↓reduceIte, Option.some.injEq] at hk
  subst hk
  obtain ⟨nd, hf⟩ := hall x p hpN hw
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  have hρ : (wordTokenBlock (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x p).1 = nd.ρ := by
    simp only [wordTokenBlock, hPB]
  rw [hρ]
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine ⟨nd.σin, leftLift T.σ nd.E.1 nd.ρ, _, termAt_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀
      κ 𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS
      hmemP hpN hw hf, by simp only [wordTokenBlock, hPB], fun j hj => ?_,
      fun z hz a ha l => hlineE x p hpN hw nd hf a ?_ l,
      (hsortE x p hpN hw nd hf).1⟩
    · have hj' : j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by rw [hPB]; dsimp only; omega
      rw [Nat.add_assoc]
      exact termReading_lt T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
        (gs.map pairVal) dflt hr x (atomBase_add_lt untyped visP tabP lensP rangeTP wordP z0P hpN hw hj')
    rw [List.mem_append]
    left
    rw [← hf.letIn z hz]
    exact ha
  · refine ⟨nd.σout, leftLift T.σ nd.E.2.1 nd.ρ, _, termAt_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop
      pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL
      RS hmemP hpN hw hf, by simp only [wordTokenBlock, hPB], fun j hj => ?_, fun z hz a ha l =>
        hlineE x p hpN hw nd hf a ?_ l, (hsortE x p hpN hw nd hf).2⟩
    · have hj' : ((PB) x p).2.1.length + j < ((PB) x p).2.1.length + ((PB) x p).2.2.length := by
        rw [hPB]; dsimp only; omega
      rw [Nat.add_assoc, Nat.add_assoc]
      exact termReading_lt T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
        (gs.map pairVal) dflt hr x (atomBase_add_lt untyped visP tabP lensP rangeTP wordP z0P hpN hw hj')
    rw [List.mem_append]
    right
    rw [← hf.letOut z hz]
    exact ha

variable (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < RT.readerCount a)

set_option quotPrecheck false in
/-- The entries of the terms of the word nodes. -/
local notation "ES" x:max => termEntries (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x

set_option quotPrecheck false in
/-- The word of an entry at a tuple. -/
local notation "TW" x:max => termWordOf (ES x) (typedDecoProgram T lo tl (P x))
  (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (fun g => g.left)
  (slotOfLab slotVal hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x))
  (memOfLab hτ pairVal (labelsLab W K (FS) x) (labelsRds W K (FS) x))

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The laws of the term tables of the word nodes** (Section 12): the entries of the terms
of the word nodes, read by the labels of the three segments, with the slot and the member of every reading decoded from
its label, have the laws of a term (`TermLaws`), for any visible classes in which every reached pair has a class and
whose representatives are reached, the condition of the word tables holding only at the typed copies of key nodes.
-/
theorem termLaws_route [RT.PrincipalReaders] (x : Context) (VC : WordClasses T M) (reached : H → Fin M.blocks → Prop)
    (ok : H → Fin M.blocks → Bool) (hok : ∀ l c, ok l c = true → reached l c)
    (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome) (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) :
    TermLaws VC ok (labelsRds W K (FS) x) slotVal pairVal (ES x) (typedDecoProgram T lo tl (P x))
      (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (𝔻 x)
      (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (P x)))
      (typedTabOk T lo (st x) (tw x) (P x) (Γ x) reached) (fun g => g.left) (TW x)
      (memOfLab hτ pairVal (labelsLab W K (FS) x) (labelsRds W K (FS) x)) (labelsLab W K (FS) x)
      (TypedKeyN (T := T) (lo := lo) (st := st x) (P := P x) (M := M)) := by
  unfold termEntries
  refine termLaws_blocksEntries VC ok _ slotVal pairVal _ _ _ _ _ _ _ _ _ _ _ (fun b ρ as hb => ?_)
    (fun i b l m c hi => typedTabOk_off (lo := lo) (hτ := hτ) (st := st x) (tw := tw x) (P := P x)
      (Γ := Γ x) reached hi b l m c) hrep
    (fun b ρ as hb t ht c hc z hz => ?_)
  · obtain ⟨σ', lam, k₀, hT, rfl, -, -, -⟩ := blockComb_termAt lo tl loT hτ untyped hcount hun arity st tw P Γ hq
      hop pv D₀ κ
      𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP
      hlineE hsortE hb
    exact atomLaws_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
      (tabP.run x) (lensP.run x) slotVal pairVal gs reached ok hrc _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo hsd
      hT hgs hslot hpair hok
  · obtain ⟨σ', lam, k₀, hT, rfl, -, hline, -⟩ := blockComb_termAt lo tl loT hτ untyped hcount hun arity st tw P Γ hq
      hop pv D₀
      κ 𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS
      hmemP hlineE hsortE hb
    have hL := atomLaws_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
      (tabP.run x) (lensP.run x) slotVal pairVal gs reached ok hrc _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo hsd
      hT hgs hslot hpair hok
    have hcb := combIn_of_blockComb _ hb
    refine combCat_classes T readers hreaders M (typedDecoProgram T lo tl (P x)) _ _ _ _ VC hcb z hL.chain hL.last
      (fun j hj => ?_) ht (hvis _ _ (hok _ _ hc))
    rw [length_preEntries] at hj
    rw [termWordOf_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
      (tabP.run x) (lensP.run x) slotVal pairVal gs hrc _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo hsd hT hgs
      hslot hpair hcb hz hj]
    exact atomLine_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
      (tabP.run x) (lensP.run x) slotVal pairVal gs _ _ dflt (htab x) (hlens x) hunlo hT hz (hline z hz) hj

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo in
/-- **The entries of the terms of the word nodes have the shape of a term**: the concatenations name earlier
entries, the references name nodes of the typed program and readings of the three segments, the letters readings of
the three segments. -/
theorem termShape_route (x : Context) :
    TermShape (labelsRds W K (FS) x) (ES x) (typedDecoProgram T lo tl (P x)).length := by
  unfold termEntries
  refine termShape_blocksEntries _ _ _ fun b ρ as hb e he => ?_
  obtain ⟨σ', lam, k₀, hT, rfl, hk, -, -⟩ := blockComb_termAt lo tl loT hτ untyped hcount hun arity st tw P Γ hq
    hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL
    RS hmemP hlineE hsortE hb
  obtain ⟨j, hj, rfl⟩ := mem_preEntries he
  unfold preEntry
  cases hx : ((atomsFrom T untyped (tabP.run x) (lensP.run x) lam (σ' (z₀ x))).getD j ((none, 0, false), 1, 1)).1.1 with
  | none =>
      exact Or.inl ⟨_, _, _, rfl, hT.refNode_lt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x)
        (D₀ x) (κ x) (𝔻 x) (tabP.run x) (lensP.run x) slotVal pairVal gs _ _ dflt (htab x) (hlens x) hlo hdual hmate
        hunlo hj hx, hk j hj⟩
  | some a => exact Or.inr ⟨_, _, rfl, hk j hj⟩

include htab hz0 hD0 in
/-- The comb of the input of a word node is a comb of the blocks. -/
theorem blockComb_in {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    BlockComb (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x)
      (blockBase (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) p) nd.ρ
      (preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p)
        (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x)))) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  refine ⟨p, _, by simpa [wordTermBlocks] using hp, by rw [getD_wordTermBlocks _ _ _ _ x hp, ite_eq_left hw],
    by simp only [wordTokenBlock, hPB], Or.inl ⟨by simp only [wordTokenBlock, hPB], rfl⟩⟩

include htab hz0 hD0 in
/-- The comb of the output of a word node is a comb of the blocks. -/
theorem blockComb_out {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    BlockComb (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x)
      (blockBase (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) p +
        combLen ((PB) x p).2.1.length) nd.ρ
      (preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + ((PB) x p).2.1.length)
        (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x)))) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  refine ⟨p, _, by simpa [wordTermBlocks] using hp, by rw [getD_wordTermBlocks _ _ _ _ x hp, ite_eq_left hw],
    by simp only [wordTokenBlock, hPB], Or.inr ⟨by simp only [wordTokenBlock, hPB], ?_⟩⟩
  simp only [wordTokenBlock, length_preEntries]

include htab hlens hr hz0 hD0 hall hmemP hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The root of the input comb of a word node** (Lemma 14.37): at every tuple of the domain its word is the untyped
selected word of the input term typed from the left lift of the input word, and its lifts are the right lift of the node
and that left lift. -/
theorem termRoot_in [RT.PrincipalReaders] {x : Context} {p : ℕ}
    (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) :
    (TW x) ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) z =
        T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
          (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z)))
          (leftLift T.σ nd.E.1 nd.ρ) ∧
      (termEntry (ES x) ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p))).2 =
        (nd.ρ, leftLift T.σ nd.E.1 nd.ρ) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  rw [termInProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
  simp only [termPbProgram_run]
  dsimp only at hPB
  rw [hPB]
  have hc := combIn_of_blockComb _ (blockComb_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP
    tabP lensP rangeTP wordP z0P (W := W) (K := K) (FL := FL) htab z₀ hz0 hD0 hp hw hf)
  exact termRoot_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
    (tabP.run x) (lensP.run x) slotVal pairVal gs hrc _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo hsd
    (termAt_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
        slotVal
      memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf) hgs hslot hpair hc hz

include htab hlens hr hz0 hD0 hall hmemP hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The root of the output comb of a word node**: its word is the untyped selected word of the output term typed
from the left lift of the output word, and its lifts are the right lift of the node and that left lift. -/
theorem termRoot_out [RT.PrincipalReaders] {x : Context} {p : ℕ}
    (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) :
    (TW x) ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) z =
        T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
          (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z)))
          (leftLift T.σ nd.E.2.1 nd.ρ) ∧
      (termEntry (ES x) ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p))).2 =
        (nd.ρ, leftLift T.σ nd.E.2.1 nd.ρ) := by
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  rw [termOutProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
  simp only [termPbProgram_run]
  have hc := combIn_of_blockComb _ (blockComb_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP
    tabP lensP rangeTP wordP z0P (W := W) (K := K) (FL := FL) htab z₀ hz0 hD0 hp hw hf)
  have e : blockBase (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) p +
      combLen ((PB) x p).2.1.length + combLen ((PB) x p).2.2.length - 1 =
      combRoot (blockBase (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) p +
        combLen ((PB) x p).2.1.length)
        (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x))).length := by
    rw [hPB]
  rw [e]
  exact termRoot_term lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
    (tabP.run x) (lensP.run x) slotVal pairVal gs hrc _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo hsd
    (termAt_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
      slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hp hw hf) hgs hslot hpair hc hz

include hr in
/-- The roots of the two combs of a word node are entries of the terms. -/
theorem termRoots_lt {x : Context} {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true) :
    (termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p) < (ES x).length ∧
      (termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p) < (ES x).length := by
  have h := termEntries_visit rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP) (kTermProgram arity W K FL) hr x hp hw
  simp only [termPbProgram_run] at h
  exact ⟨by omega, h.2.2⟩

variable (VC : WordClasses T M) (reached : H → Fin M.blocks → Prop) (ok : H → Fin M.blocks → Bool)
  (hok : ∀ l c, ok l c = true → reached l c) (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
  (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) {nH nG : ℕ} (eH : H ≃ Fin nH)
  (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG) (L0 B : Context → ℕ) (pre : Context → FoldDefs r)
  (hB : ∀ x, (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length ≤ B x)
  (hL0 : ∀ x, L0 x + (typedDecoProgram T lo tl (P x)).length * tabWidth VC nH nG ≤ B x)
  (hpre : ∀ x j (hj : j < (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
      (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
        (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p)
            (fun x => (kTermProgram arity W K FL).run x) x)).length),
    ∃ h' : B x + j < (pre x).length, (pre x)[B x + j] =
      (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
        (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
          (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p) (fun x => (kTermProgram arity W K FL).run x) x))[j])
  (hrel0 : ∀ x, ∀ j < (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x) j =
      FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)
        (fibreDefs id (labelsRds W K
          (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
            lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)) j)
  (hrelT : ∀ x, ∀ i < (typedDecoProgram T lo tl (P x)).length, ∀ b l m c Kc,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x)
      (tabIdx VC eH eG (L0 x) i b l m c Kc) = fun z =>
      typedTabOk T lo (st x) (tw x) (P x) (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram T lo tl (P x))
          (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (𝔻 x)
          (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (P x))) i b l m.left c Kc z)

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair hok hvis hrep hB hL0
  hpre hrel0 hrelT in
/-- **The relation of the fold at the keys of every entry of the terms is the table of the entry**
(Section 12), the definitions of the term tables placed at `B x` in the fold after the fibres of the
readings and the word
tables. -/
theorem termTabs_rel [RT.PrincipalReaders] (x : Context) : ∀ u < (ES x).length, ∀ c Kc,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x) (termIdx VC (B x) u c Kc) =
      termTab VC ok (ES x) (𝔻 x) (TW x) (TypedKeyN (T := T) (lo := lo) (st := st x) (P := P x) (M := M)) u c Kc :=
  termDefs_rel VC eH eG (L0 x) (B x) ok (labelsRds W K (FS) x) gs slotVal pairVal (ES x)
    (typedDecoProgram T lo tl (P x)).length (typedDecoProgram T lo tl (P x))
    (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (𝔻 x)
    (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (P x)))
    (typedTabOk T lo (st x) (tw x) (P x) (Γ x) reached) (fun g => g.left) (TW x)
    (memOfLab hτ pairVal (labelsLab W K (FS) x) (labelsRds W K (FS) x)) (labelsLab W K (FS) x)
    (TypedKeyN (T := T) (lo := lo) (st := st x) (P := P x) (M := M)) (hB x) (hL0 x)
    (termShape_route lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
      slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate
      hunlo x)
    (termLaws_route lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
      slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate
      hunlo hsd hgs
      hslot hpair hrc x VC reached ok hok hvis hrep) hgs hslot hpair (hpre x) (hrel0 x) (hrelT x)

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo slotVal memLabProgram dflt pairVal gs RS in
/-- **The nodes below an entry of a comb of the blocks are typed copies of key nodes**, when the lines are closed under
the dual: the letters of the terms of the word nodes are lines and their references read nodes fitting the sorts of the
start readers (`blockComb_termAt`), so the node of every reference atom is a key node (`TermAt.ref_key_n`), and the
entries below an
entry of a comb are entries of the comb (`CombIn.term_line`). -/
theorem termLine_blockComb (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    {x : Context} {b : ℕ} {ρ : H} {as : List (TermEntry RT H)}
    (hb : BlockComb (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x) b ρ as) {u : ℕ}
    (h₁ : b ≤ u) (h₂ : u < b + combLen as.length) : TermLine (ES x) (TypedKeyN (T := T) (lo := lo) (st := st x) (P :=
    P x) (M := M)) u :=
    by
  have hc := combIn_of_blockComb _ hb
  obtain ⟨σ', lam, k₀, hT, rfl, -, hlσ, hsσ⟩ := blockComb_termAt lo tl loT hτ untyped hcount hun arity st tw P Γ hq
    hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL
    RS hmemP hlineE hsortE hb
  refine hc.term_line _ (fun j hj x' y' => ?_) (fun j hj i k bb hr' => ?_) h₁ h₂
  · rw [length_preEntries] at hj
    rw [termEntry_preEntries _ _ hj]
    unfold preEntry
    split <;> simp
  · rw [length_preEntries] at hj
    exact hT.ref_key_n lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x) (𝔻 x)
      (tabP.run x) (lensP.run x) slotVal pairVal gs _ _ dflt (htab x) (hlens x) hlo hdual hmate hunlo
      (hlσ (z₀ x) hT.dom) hdl hsσ hj hr'

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair hrc hok hvis hrep hB
  hL0 hpre hrel0 hrelT in
/-- **The table of the input of a word node in the fold** (Lemma 14.36): at the key `(c, K)` of the root of its input
comb, the tuples of the domain at which the condition holds at the right lift of the node and the untyped selected word
of the input term, typed from the left lift of the input word, carries `c` into the class `K` there, when the lines are
closed under the dual (the nodes below the root are then key nodes, `termLine_blockComb`). -/
theorem termTab_root_in [RT.PrincipalReaders] {x : Context} {p : ℕ}
    (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) c Kc) z ↔
      ok nd.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P
            x))
          (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z)))
          (leftLift T.σ nd.E.1 nd.ρ)) c).bind (VC.classOf (leftLift T.σ nd.E.1 nd.ρ)) = some Kc := by
  rw [termTabs_rel lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
    slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate hunlo
    hsd hgs
    hslot hpair hrc VC reached ok hok hvis hrep eH eG L0 B pre hB hL0 hpre hrel0 hrelT x _
    (termRoots_lt (untyped := untyped) (visP := visP) (tabP := tabP) (lensP := lensP) (rangeTP := rangeTP)
      (wordP := wordP) (z0P := z0P) (arity := arity) (W := W) (K := K) (FL := FL) (hr := hr) hp hw).1 c Kc]
  unfold termTab
  have hline : TermLine (ES x) (TypedKeyN (T := T) (lo := lo) (st := st x) (P := P x) (M := M))
      ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) := by
    have hb := blockComb_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP
      wordP z0P (W := W) (K := K) (FL := FL) htab z₀ hz0 hD0 hp hw hf
    have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab
      z₀ hz0 hD0 hf
    have hn := combLen_pos (preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p)
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x)))).length
    rw [termInProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
    simp only [termPbProgram_run]
    dsimp only at hPB
    rw [hPB]
    dsimp only
    rw [length_preEntries] at hn
    exact termLine_blockComb lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP
      wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual
      hmate
      hunlo hdl hb (by omega) (by rw [length_preEntries]; omega)
  have hR := fun hz => termRoot_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
    rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlo hdual hmate
    hunlo hsd hgs hslot hpair hrc hp hw hf (z := z) hz
  constructor
  · rintro ⟨h₁, -, hz, h₂⟩
    rw [(hR hz).2] at h₁ h₂
    rw [(hR hz).1] at h₂
    exact ⟨h₁, hz, h₂⟩
  · rintro ⟨h₁, hz, h₂⟩
    rw [(hR hz).2, (hR hz).1]
    exact ⟨h₁, hline, hz, h₂⟩

include htab hlens hr hz0 hD0 hall hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair hrc hok hvis hrep hB
  hL0 hpre hrel0 hrelT in
/-- **The table of the output of a word node in the fold** (Lemma 14.36): as `termTab_root_in`, at
the root of its output
comb, with the output term and the left lift of the output word. -/
theorem termTab_root_out [RT.PrincipalReaders] {x : Context} {p : ℕ}
    (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true)
    {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) c Kc) z ↔
      ok nd.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P
            x))
          (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z)))
          (leftLift T.σ nd.E.2.1 nd.ρ)) c).bind (VC.classOf (leftLift T.σ nd.E.2.1 nd.ρ)) = some Kc := by
  rw [termTabs_rel lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
    slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate hunlo
    hsd hgs
    hslot hpair hrc VC reached ok hok hvis hrep eH eG L0 B pre hB hL0 hpre hrel0 hrelT x _
    (termRoots_lt (untyped := untyped) (visP := visP) (tabP := tabP) (lensP := lensP) (rangeTP := rangeTP)
      (wordP := wordP) (z0P := z0P) (arity := arity) (W := W) (K := K) (FL := FL) (hr := hr) hp hw).2 c Kc]
  unfold termTab
  have hline : TermLine (ES x) (TypedKeyN (T := T) (lo := lo) (st := st x) (P := P x) (M := M))
      ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run (x, p)) := by
    have hb := blockComb_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP
      wordP z0P (W := W) (K := K) (FL := FL) htab z₀ hz0 hD0 hp hw hf
    have hn := combLen_pos (preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + ((PB) x p).2.1.length)
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x)))).length
    have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab
      z₀ hz0 hD0 hf
    rw [termOutProgram_run rangeTP wordP _ (kTermProgram arity W K FL) hr x hp.le]
    simp only [termPbProgram_run]
    rw [length_preEntries] at hn
    dsimp only at hPB hb ⊢
    simp only [hPB] at hb ⊢
    refine termLine_blockComb lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP
      wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual
      hmate
      hunlo hdl hb ?_ ?_
    · omega
    · rw [length_preEntries]
      omega
  have hR := fun hz => termRoot_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP
    rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hlo hdual hmate
    hunlo hsd hgs hslot hpair hrc hp hw hf (z := z) hz
  constructor
  · rintro ⟨h₁, -, hz, h₂⟩
    rw [(hR hz).2] at h₁ h₂
    rw [(hR hz).1] at h₂
    exact ⟨h₁, hz, h₂⟩
  · rintro ⟨h₁, hz, h₂⟩
    rw [(hR hz).2, (hR hz).1]
    exact ⟨h₁, hline, hz, h₂⟩

end Route

end SymPlGH.Record.Direct
