module

public import SymPlGH.Even.Direct.TermPar4
public import SymPlGH.Even.Direct.TD.TDWalkPairs

/-!
# Four walk terms keyed jointly along the walk

Lemmas 14.36 and 14.37, at the typed datum, read with the lists at the lifts of Lemma 13.27 (the list stored for a
component at the lifts is the pair `(g, t)`, the lists composing in the semidirect
product), every element of the subgroup generated on the disjoint union by the permitted lists preserving the
operations (Lemma 13.28).

The top label of a node at a right lift with the twist of the node is a pair of the semidirect product, the product of
the pairs of the arms of a composite or a tensor product (`topPair_comp`, `topPair_tensor`). Read at four tuples of
labels, the pairs of a node commute with the operation when those of its occurrence variables do and lie in the
subgroup `Γ` (`OccPairs4`, `topPair_comm4`). So the output walk at the lifts, read at four readings of the typed program
with its labels and its leaf outputs, keeps four input terms keyed jointly (`Par4`) at the left lifts of the inputs of
its nodes (`par4_outOL`), when every leaf does, for any representation of the selected words by typed terms whose
cuts and concatenations are those of the pruned terms and whose moves keep four terms keyed jointly (`Par4SelAlg`).
The typed terms with a move of the terms (`typedSelAlg`) are such a representation when the move keeps four terms
keyed jointly (`par4SelAlgTyped`); the typed terms of the walk (`liftSelTyped`) are the instance at its move
(`liftSelTyped_eq_typedSelAlg`, `par4SelAlg_liftSelTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef noDupRef_take noDupRef_drop)

/-! ## The pairs of the nodes at four tuples -/

section Pairs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H)

/-- **The pairs of the occurrence variables at four tuples lie in `Γ` and commute** (Lemmas 13.19 and 13.28): at every
occurrence of a compressed expression read at a right lift, the labels decoded from its variable at the four tuples
with
the twist of the occurrence at the lift, the right lifts passed to the arms as by the walk. -/
def OccPairs4 : CExpr R₀.signature → (Fin 4 → List (Fin d)) → H → Prop
  | .occ k, y, ρ =>
      (∀ w, (⟨(((y w).head?).bind (Expr.decodePerm code)).getD 1, permTwist (inProgram (.occ k)) (outP (.occ k)) ρ⟩ :
        RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ) ∧
      Comm4 hτ hq hop fun w => ⟨(((y w).head?).bind (Expr.decodePerm code)).getD 1,
        permTwist (inProgram (.occ k)) (outP (.occ k)) ρ⟩
  | .comp f g, y, ρ => OccPairs4 f (fun w => (y w).take (nVars f)) ρ ∧ OccPairs4 g (fun w => (y w).drop (nVars f)) ρ
  | .tensor f g, y, ρ => OccPairs4 f (fun w => (y w).take (nVars f)) (permLift (outP g) ρ) ∧
      OccPairs4 g (fun w => (y w).drop (nVars f)) ρ
  | .read _, _, _ => True
  | .select _, _, _ => True
  | .table _ _ _, _, _ => True
  | .identity _, _, _ => True
  | .cup _, _, _ => True
  | .cap _, _, _ => True

/-- **The pairs of the occurrence variables at each of the four tuples lie in `Γ`.** -/
theorem occPairsIn_of_occPairs4 : ∀ (s : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (ρ : H),
    OccPairs4 hτ Γ hq hop code inProgram outP s y ρ → ∀ w, OccPairsIn code inProgram outP Γ s (y w) ρ
  | .occ _, _, _, h, w => h.1 w
  | .comp f g, _, ρ, h, w => ⟨occPairsIn_of_occPairs4 f _ ρ h.1 w, occPairsIn_of_occPairs4 g _ ρ h.2 w⟩
  | .tensor f g, _, ρ, h, w => ⟨occPairsIn_of_occPairs4 f _ _ h.1 w, occPairsIn_of_occPairs4 g _ ρ h.2 w⟩
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .table _ _ _, _, _, _, _ => trivial
  | .identity _, _, _, _, _ => trivial
  | .cup _, _, _, _, _ => trivial
  | .cap _, _, _, _, _ => trivial

variable {X : CompressedExpansion R₀.signature} (ws : WordProgram)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

include hinP houtP in
/-- **The pair of a composite is the product of the pairs of its arms, the second first** (Lemma 13.19). -/
theorem topPair_comp {f g : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp f g) = some (E, ps)) (y : List (Fin d)) (ρ : H) :
    (⟨topCL code act inProgram outP (.comp f g) y ρ, permTwist (inProgram (.comp f g)) (outP (.comp f g)) ρ⟩ :
        RT.Perms ⋊[actHom hτ.act hτ.mul] H) =
      ⟨topCL code act inProgram outP g (y.drop (nVars f)) ρ, permTwist (inProgram g) (outP g) ρ⟩ *
        ⟨topCL code act inProgram outP f (y.take (nVars f)) ρ, permTwist (inProgram f) (outP f) ρ⟩ := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  have e₁ : outP f = inProgram g := (houtP f hf).trans (hinP g hg).symm
  have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE).trans (hinP f hf).symm
  have e₃ : outP (.comp f g) = outP g := (houtP _ hE).trans (houtP g hg).symm
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, actHom_apply, ← e₁]
    rfl
  · rw [SemidirectProduct.mul_right, e₂, e₃, ← e₁]
    simp only [permTwist, permLift]
    group

include hinP houtP in
/-- **The pair of a tensor product is the product of the pairs of its arms**, the first read at the right lift after
the output of the second (Lemma 13.19). -/
theorem topPair_tensor {f g : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) (y : List (Fin d)) (ρ : H) :
    (⟨topCL code act inProgram outP (.tensor f g) y ρ, permTwist (inProgram (.tensor f g)) (outP (.tensor f g)) ρ⟩ :
        RT.Perms ⋊[actHom hτ.act hτ.mul] H) =
      ⟨topCL code act inProgram outP f (y.take (nVars f)) (permLift (outP g) ρ),
          permTwist (inProgram f) (outP f) (permLift (outP g) ρ)⟩ *
        ⟨topCL code act inProgram outP g (y.drop (nVars f)) ρ, permTwist (inProgram g) (outP g) ρ⟩ := by
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
  have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
    rw [hinP _ hE, hinP f hf, hinP g hg]
    exact wordPerm_append T.σ u u'
  have e₃ : outP (.tensor f g) = outP g * outP f := by
    rw [houtP _ hE, houtP f hf, houtP g hg]
    exact wordPerm_append T.σ v v'
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, actHom_apply]
    rfl
  · rw [SemidirectProduct.mul_right, e₂, e₃]
    simp only [permTwist, permLift]
    group

/-- The lists of the unit commute. -/
theorem comm4_one (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) :
    Comm4 hτ hq hop fun _ => (1 : RT.Perms ⋊[actHom hτ.act hτ.mul] H) := by
  have e : pairList hτ hq (1 : RT.Perms ⋊[actHom hτ.act hτ.mul] H) = 1 := by
    rw [pairList, map_one]
    apply Equiv.ext
    intro x
    apply RT.sortFrameSlot_injective hq Finset.univ
    rw [RT.sortFrameSlot_sortFrameList]
    rfl
  show hop.Commutes (pairList hτ hq 1, pairList hτ hq 1, pairList hτ hq 1, pairList hτ hq 1)
  rw [e]
  exact (hop.commuting hinj).one_mem

include hinP houtP hleafU in
/-- **The pairs of a node at four tuples commute** (Lemmas 13.19 and 13.28) when the pairs of its occurrence variables
lie
in `Γ` and commute: the pairs of composites and tensor products are products of the pairs of their arms, the other
nodes have the pair `1`. -/
theorem topPair_comm4 (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (ρ : H),
      OccPairs4 hτ Γ hq hop code inProgram outP c y ρ →
        Comm4 hτ hq hop fun w => ⟨topCL code act inProgram outP c (y w) ρ, permTwist (inProgram c) (outP c) ρ⟩
  | .occ _, _, _, _, _, _, h => h.2
  | .comp f g, E, ps, hE, y, ρ, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have hm := comm4_mul hτ hq hop hinj (topPair_comm4 hinj g hg _ ρ h.2) (topPair_comm4 hinj f hf _ ρ h.1)
      have e₀ : (fun w => (⟨topCL code act inProgram outP (.comp f g) (y w) ρ,
          permTwist (inProgram (.comp f g)) (outP (.comp f g)) ρ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) =
          fun w => ⟨topCL code act inProgram outP g ((y w).drop (nVars f)) ρ, permTwist (inProgram g) (outP g) ρ⟩ *
            ⟨topCL code act inProgram outP f ((y w).take (nVars f)) ρ, permTwist (inProgram f) (outP f) ρ⟩ :=
        funext fun w => topPair_comp hτ code inProgram outP ws hinP houtP hE (y w) ρ
      rw [e₀]
      exact hm
  | .tensor f g, E, ps, hE, y, ρ, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      have hm := comm4_mul hτ hq hop hinj (topPair_comm4 hinj f hf _ _ h.1) (topPair_comm4 hinj g hg _ ρ h.2)
      have e₀ : (fun w => (⟨topCL code act inProgram outP (.tensor f g) (y w) ρ,
          permTwist (inProgram (.tensor f g)) (outP (.tensor f g)) ρ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) =
          fun w => ⟨topCL code act inProgram outP f ((y w).take (nVars f)) (permLift (outP g) ρ),
              permTwist (inProgram f) (outP f) (permLift (outP g) ρ)⟩ *
            ⟨topCL code act inProgram outP g ((y w).drop (nVars f)) ρ, permTwist (inProgram g) (outP g) ρ⟩ :=
        funext fun w => topPair_tensor hτ code inProgram outP ws hinP houtP hE (y w) ρ
      rw [e₀]
      exact hm
  | .read a, E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.read a)) (outP (.read a)) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.read a) trivial (fun _ h => by cases h) hE, permTwist, inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj
  | .select ls, E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.select ls)) (outP (.select ls)) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.select ls) trivial (fun _ h => by cases h) hE, permTwist, inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj
  | .table l a b, E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.table l a b)) (outP (.table l a b)) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.table l a b) trivial (fun _ h => by cases h) hE, permTwist,
          inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj
  | .identity w', E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.identity w')) (outP (.identity w')) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.identity w') trivial (fun _ h => by cases h) hE, permTwist,
          inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj
  | .cup w', E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.cup w')) (outP (.cup w')) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.cup w') trivial (fun _ h => by cases h) hE, permTwist, inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj
  | .cap w', E, _, hE, y, ρ, _ => by
      have ht : permTwist (inProgram (.cap w')) (outP (.cap w')) ρ = 1 := by
        rw [hinP _ hE, houtP _ hE, hleafU (.cap w') trivial (fun _ h => by cases h) hE, permTwist, inv_mul_cancel]
      simp only [topCL, ht]
      exact comm4_one hτ hq hop hinj

end Pairs

/-! ## Pruning and the cuts -/

section Prune

variable {L : ExactFieldPresentation} {RT : RecordDatum L} (PT : DecoProgram) (DT : DecoReading RT)

/-- **Pruning is idempotent.** -/
theorem pruneSel_pruneSel : ∀ σ : DecoSel RT RT.Perms, pruneSel PT (pruneSel PT σ) = pruneSel PT σ
  | .lit _ => rfl
  | .ref a m b => by
      by_cases h : PT.len a = 0
      · rw [pruneSel_ref, ite_eq_left h]
        rfl
      · rw [pruneSel_ref, ite_eq_right h, pruneSel_ref, ite_eq_right h]
  | .cat x y => by
      change DecoSel.cat (pruneSel PT (pruneSel PT x)) (pruneSel PT (pruneSel PT y)) = _
      rw [pruneSel_pruneSel x, pruneSel_pruneSel y]
      rfl
  | .dupRef _ _ _ _ => rfl

/-- Pruning keeps the length. -/
theorem len_pruneSel : ∀ σ : DecoSel RT RT.Perms, DecoSel.len PT (pruneSel PT σ) = DecoSel.len PT σ
  | .lit _ => rfl
  | .ref a m b => by
      by_cases h : PT.len a = 0
      · rw [pruneSel_ref, ite_eq_left h]
        exact h.symm
      · rw [pruneSel_ref, ite_eq_right h]
  | .cat x y => by
      change DecoSel.len PT (pruneSel PT x) + DecoSel.len PT (pruneSel PT y) = DecoSel.len PT x + DecoSel.len PT y
      rw [len_pruneSel x, len_pruneSel y]
  | .dupRef _ _ _ _ => rfl

/-- **The pruned prefix of a pruned term is the pruned prefix of the term.** -/
theorem pruneSel_take_pruneSel : ∀ (k : ℕ) (σ : DecoSel RT RT.Perms),
    pruneSel PT (DecoSel.take PT DT k (pruneSel PT σ)) = pruneSel PT (DecoSel.take PT DT k σ)
  | _, .lit _ => rfl
  | k, .ref a m b => by
      by_cases h : PT.len a = 0
      · rw [pruneSel_ref, ite_eq_left h]
        change DecoSel.lit (([] : SelWord RT).take k) = pruneSel PT (DecoSel.refTake PT DT a m b k)
        rw [List.take_nil, pruneSel_refTake_of_len DT h m b k]
      · rw [pruneSel_ref, ite_eq_right h]
  | k, .cat x y => by
      change pruneSel PT (DecoSel.take PT DT k (.cat (pruneSel PT x) (pruneSel PT y))) = _
      simp only [DecoSel.take]
      rw [len_pruneSel PT x]
      split_ifs
      · exact pruneSel_take_pruneSel k x
      · change DecoSel.cat (pruneSel PT (pruneSel PT x))
          (pruneSel PT (DecoSel.take PT DT (k - DecoSel.len PT x) (pruneSel PT y))) =
          DecoSel.cat (pruneSel PT x) (pruneSel PT (DecoSel.take PT DT (k - DecoSel.len PT x) y))
        rw [pruneSel_pruneSel PT x, pruneSel_take_pruneSel _ y]
  | _, .dupRef _ _ _ _ => rfl

/-- **The pruned suffix of a pruned term is the pruned suffix of the term.** -/
theorem pruneSel_drop_pruneSel : ∀ (k : ℕ) (σ : DecoSel RT RT.Perms),
    pruneSel PT (DecoSel.drop PT DT k (pruneSel PT σ)) = pruneSel PT (DecoSel.drop PT DT k σ)
  | _, .lit _ => rfl
  | k, .ref a m b => by
      by_cases h : PT.len a = 0
      · rw [pruneSel_ref, ite_eq_left h]
        change DecoSel.lit (([] : SelWord RT).drop k) = pruneSel PT (DecoSel.refDrop PT DT a m b k)
        rw [List.drop_nil, pruneSel_refDrop_of_len DT h m b k]
      · rw [pruneSel_ref, ite_eq_right h]
  | k, .cat x y => by
      change pruneSel PT (DecoSel.drop PT DT k (.cat (pruneSel PT x) (pruneSel PT y))) = _
      simp only [DecoSel.drop]
      rw [len_pruneSel PT x]
      split_ifs
      · exact pruneSel_drop_pruneSel _ y
      · change DecoSel.cat (pruneSel PT (DecoSel.drop PT DT k (pruneSel PT x))) (pruneSel PT (pruneSel PT y)) =
          DecoSel.cat (pruneSel PT (DecoSel.drop PT DT k x)) (pruneSel PT y)
        rw [pruneSel_pruneSel PT y, pruneSel_drop_pruneSel k x]
  | _, .dupRef _ _ _ _ => rfl

end Prune

/-! ## Typed terms with a move -/

section TypedAlg

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (PT : DecoProgram)
  (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)

/-- **The selected words at the lifts as typed terms with a move of the terms** (Lemma 14.37 at the typed datum;
Lemmas 13.19 and 13.25): the terms over the program `PT` without the slots of the duplications of COPY, denoting their
untyped selected words, a prefix or a suffix the pruned cut of the term, the move of a selection the move `mvT` of its
term, which keeps the terms without such slots and denotes the moved untyped selected word. -/
def typedSelAlg (mvT : RT.Perms → H → DecoSel RT RT.Perms → DecoSel RT RT.Perms)
    (hnd : ∀ g l τ, NoDupRef τ → NoDupRef (mvT g l τ))
    (hden : ∀ g l τ, NoDupRef τ → untypeSel readers un hun (DecoSel.den PT DT (mvT g l τ)) =
      T.moveSel readers hreaders g l (untypeSel readers un hun (DecoSel.den PT DT τ))) :
    LiftSelAlg n readers RT.Perms H (T.moveSel readers hreaders) where
  Sel := {τ : DecoSel RT RT.Perms // NoDupRef τ}
  den τ := untypeSel readers un hun (DecoSel.den PT DT τ.1)
  lit s := ⟨.lit (retypeSel T readers hreaders s), trivial⟩
  den_lit s := untypeSel_retypeSel T readers hreaders un hun hunlo s
  take k τ := ⟨pruneSel PT (DecoSel.take PT DT k τ.1), noDupRef_pruneSel PT _ (noDupRef_take PT DT k τ.1 τ.2)⟩
  den_take k τ := by
    show untypeSel readers un hun (DecoSel.den PT DT (pruneSel PT (DecoSel.take PT DT k τ.1))) = _
    rw [den_pruneSel, DecoSel.den_take, untypeSel_take]
  drop k τ := ⟨pruneSel PT (DecoSel.drop PT DT k τ.1), noDupRef_pruneSel PT _ (noDupRef_drop PT DT k τ.1 τ.2)⟩
  den_drop k τ := by
    show untypeSel readers un hun (DecoSel.den PT DT (pruneSel PT (DecoSel.drop PT DT k τ.1))) = _
    rw [den_pruneSel, DecoSel.den_drop, untypeSel_drop]
  cat a b := ⟨.cat a.1 b.1, ⟨a.2, b.2⟩⟩
  den_cat a b := untypeSel_append readers un hun _ _
  move g l τ := ⟨mvT g l τ.1, hnd g l τ.1 τ.2⟩
  den_move g l τ := hden g l τ.1 τ.2

variable (act : H → RT.Perms → RT.Perms) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

end TypedAlg

/-! ## The output walk at four readings -/

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  {ι : Type} (pv : ι → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : ι → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hS : T.ActsOnSorts readers hreaders act)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) {X : CompressedExpansion R₀.signature}
  (ws : WordProgram)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

/-- The datum letters of the typed reading are those of the typed letters. -/
theorem tdReading_lo_typed (D₀' : DecoReading R₀) (vals : ℕ → RT.Perms) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ x l, (tdReading D₀' loT untyped hcount vals P act κ).lo (tl x l) = T.lo l (lo x) :=
  hlo

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

/-- **A representation of the selected words at the lifts by typed terms whose moves keep four terms keyed jointly**
(Lemmas 13.25, 13.27, 13.28, 14.36 and 14.37): at the typed reading of every point `z`, a
representation of the selected words at the lifts and a term of every selection, denoting it, without the slots of the
duplications of COPY, the pruned cuts and concatenations of the selections those of their pruned terms; and at four
points, four selections whose pruned terms are keyed jointly at a lift `μ`, moved by
labels at a lift `l` whose pairs with the twist `l⁻¹ μ` lie in `Γ` and commute, have pruned terms keyed jointly at
`l`. -/
structure Par4SelAlg where
  A : ι → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders)
  tm : (z : ι) → (A z).Sel → DecoSel RT RT.Perms
  den_tm : ∀ z σ, (A z).den σ = untypeSel readers untyped hun (DecoSel.den PT (DZ z) (tm z σ))
  noDup_tm : ∀ z σ, NoDupRef (tm z σ)
  take_tm : ∀ z k σ, pruneSel PT (tm z ((A z).take k σ)) =
    pruneSel PT (DecoSel.take PT (DZ z) k (pruneSel PT (tm z σ)))
  drop_tm : ∀ z k σ, pruneSel PT (tm z ((A z).drop k σ)) =
    pruneSel PT (DecoSel.drop PT (DZ z) k (pruneSel PT (tm z σ)))
  cat_tm : ∀ z σ σ', pruneSel PT (tm z ((A z).cat σ σ')) = .cat (pruneSel PT (tm z σ)) (pruneSel PT (tm z σ'))
  move4 : ∀ (zs : Fin 4 → ι) (g : Fin 4 → RT.Perms) (μ l : H) (σ : (w : Fin 4) → (A (zs w)).Sel),
    Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ μ
      (fun w => pruneSel PT (tm (zs w) (σ w))) →
    (∀ w, (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ) →
    Comm4 hτ hq hop (fun w => (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) →
    Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ l
      (fun w => pruneSel PT (tm (zs w) ((A (zs w)).move (g w) l (σ w))))

/-- **The typed terms with a move keeping four terms keyed jointly** (`typedSelAlg`): a move of the terms at every
point, keeping the terms without the slots of the duplications, denoting the moved untyped selected word, and
moving four terms keyed jointly at a lift `μ` by labels at `l` whose pairs with the twist
`l⁻¹ μ` lie in `Γ` and commute to four pruned terms keyed jointly at `l`. -/
def par4SelAlgTyped (mvT : ι → RT.Perms → H → DecoSel RT RT.Perms → DecoSel RT RT.Perms)
    (hnd : ∀ z g l τ, NoDupRef τ → NoDupRef (mvT z g l τ))
    (hden : ∀ z g l τ, NoDupRef τ → untypeSel readers untyped hun (DecoSel.den PT (DZ z) (mvT z g l τ)) =
      T.moveSel readers hreaders g l (untypeSel readers untyped hun (DecoSel.den PT (DZ z) τ)))
    (hmv4 : ∀ (zs : Fin 4 → ι) (g : Fin 4 → RT.Perms) (μ l : H) (σ : Fin 4 → DecoSel RT RT.Perms),
      (∀ w, NoDupRef (σ w)) →
      Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ μ
        (fun w => pruneSel PT (σ w)) →
      (∀ w, (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ) →
      Comm4 hτ hq hop (fun w => (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) →
      Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ l
        (fun w => pruneSel PT (mvT (zs w) (g w) l (σ w)))) :
    Par4SelAlg lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun where
  A z := typedSelAlg T readers hreaders untyped hun PT (DZ z) hunlo (mvT z) (hnd z) (hden z)
  tm _ σ := σ.1
  den_tm _ _ := rfl
  noDup_tm _ σ := σ.2
  take_tm z k σ := by
    show pruneSel PT (pruneSel PT (DecoSel.take PT (DZ z) k σ.1)) = _
    rw [pruneSel_pruneSel, pruneSel_take_pruneSel]
  drop_tm z k σ := by
    show pruneSel PT (pruneSel PT (DecoSel.drop PT (DZ z) k σ.1)) = _
    rw [pruneSel_pruneSel, pruneSel_drop_pruneSel]
  cat_tm _ _ _ := rfl
  move4 zs g μ l σ hP hg hc := hmv4 zs g μ l (fun w => (σ w).1) (fun w => (σ w).2) hP hg hc

set_option quotPrecheck false in
local notation "HC" z => refCons_typed T untyped lo tl P (DZ z) hmate hdual
  (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ z) (fun h => (pv z h).left) hlo) hunlo

include hinP houtP hleafU hun hpos hlo hdual hsd hmate hκ hinj hunlo in
/-- **The output walk at four readings keeps four input terms keyed jointly**
(Lemmas 13.25, 13.27, 13.28, 14.36 and 14.37; as `good_outOL`): for typed terms whose moves keep
four terms keyed jointly (`Par4SelAlg`),
read at four points whose values of the decorations lie in `Γ`, have the twists `tw` and commute, at a node with an
expansion whose frame satisfies an invariant `J` passed to the arms, whose occurrence pairs at the four points lie in
`Γ` and commute, four inputs of the input letters keyed jointly at the left lift of the input give four outputs keyed
jointly at the left lift of the output, when every leaf does and the outputs have the letters of the output words. -/
theorem par4_outOL [RT.PrincipalReaders]
    (𝒜 : Par4SelAlg lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun) (zs : Fin 4 → ι)
    (hΓ : ∀ w h, pv (zs w) h ∈ Γ) (hpvr : ∀ w h, (pv (zs w) h).right = tw h)
    (hpv4 : ∀ h, Comm4 hτ hq hop fun w => pv (zs w) h)
    (HoutL : (w : Fin 4) → CExpr R₀.signature → List (Fin d) → ℕ → H → (𝒜.A (zs w)).Sel → (𝒜.A (zs w)).Sel)
    (J : H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hJc : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.comp f g) y off →
      J ρ f (fun w => (y w).take (nVars f)) off ∧ J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f))
    (hJt : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.tensor f g) y off →
      J (permLift (outP g) ρ) f (fun w => (y w).take (nVars f)) off ∧
        J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f))
    (hletW : ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : (w : Fin 4) → (𝒜.A (zs w)).Sel) (w : Fin 4), J ρ s y off →
        ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = E.1 →
          ((𝒜.A (zs w)).den (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL w) s (y w) off ρ (σ w))).map
            Sigma.fst = E.2.1)
    (hleaf4 : ∀ s : CExpr R₀.signature, IsLeafC s → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : (w : Fin 4) → (𝒜.A (zs w)).Sel), J ρ s y off → (∀ w, ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = E.1) →
        Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
          (permLift (inProgram s) ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (σ w))) →
          Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
            (permLift (outP s) ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (HoutL w s (y w) off ρ (σ w))))) :
    ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : (w : Fin 4) → (𝒜.A (zs w)).Sel), J ρ s y off → OccPairs4 hτ Γ hq hop code inProgram outP s y ρ →
        (∀ w, ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = E.1) →
        Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
          (permLift (inProgram s) ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (σ w))) →
          Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
            (permLift (outP s) ρ)
            (fun w => pruneSel PT (𝒜.tm (zs w) (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL w) s (y w) off ρ
              (σ w))))
  | .comp f g, E, ps, hE, y, off, ρ, σ, hJs, hOs, hσ, hP => by
      obtain ⟨u, v, w', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      obtain ⟨hJf, hJg⟩ := hJc ρ f g y off hJs
      have e₁ : outP f = inProgram g := (houtP f hf).trans (hinP g hg).symm
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE).trans (hinP f hf).symm
      have e₃ : outP (.comp f g) = outP g := (houtP _ hE).trans (houtP g hg).symm
      rw [e₂] at hP
      have hof := par4_outOL 𝒜 zs hΓ hpvr hpv4 HoutL J hJc hJt hletW hleaf4 f hf _ off ρ σ hJf hOs.1 hσ hP
      rw [e₁] at hof
      rw [e₃]
      exact par4_outOL 𝒜 zs hΓ hpvr hpv4 HoutL J hJc hJt hletW hleaf4 g hg _ _ ρ _ hJg hOs.2
        (fun w => hletW f hf _ off ρ σ w hJf (hσ w)) hof
  | .tensor f g, E, ps, hE, y, off, ρ, σ, hJs, hOs, hσ, hP => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨hJf, hJg⟩ := hJt ρ f g y off hJs
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      have e₃ : outP (.tensor f g) = outP g * outP f := by
        rw [houtP _ hE, houtP f hf, houtP g hg]
        exact wordPerm_append T.σ v v'
      have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
      have hσ' : ∀ w, ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = u ++ u' := hσ
      -- the input of the left arm
      set lamL := permLift (inProgram f) (permLift (outP g) ρ) with hlamL
      set μ₁ := permLift (inProgram (.tensor f g)) ρ with hμ₁
      have htw : lamL⁻¹ * μ₁ = permTwist (inProgram g) (outP g) ρ := by
        rw [hlamL, hμ₁, e₂]
        simp only [permTwist, permLift]
        group
      have hOcc := occPairsIn_of_occPairs4 hτ Γ hq hop code inProgram outP g _ ρ hOs.2
      have hpair : ∀ w, (⟨topCL code act inProgram outP g ((y w).drop (nVars f)) ρ, lamL⁻¹ * μ₁⟩ :
          RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ := fun w => by
        rw [htw]
        exact topPair_mem code inProgram outP Γ act ws T.σ (fun _ _ => rfl) hinP houtP hleafU g hg _ ρ (hOcc w)
      have hcomm : Comm4 hτ hq hop fun w => (⟨topCL code act inProgram outP g ((y w).drop (nVars f)) ρ, lamL⁻¹ * μ₁⟩ :
          RT.Perms ⋊[actHom hτ.act hτ.mul] H) := by
        rw [htw]
        exact topPair_comm4 hτ Γ hq hop code inProgram outP ws hinP houtP hleafU hinj g hg _ ρ hOs.2
      have htake := par4_take lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        hun hlo hdual hmate hunlo hpos hsd hκ hΓ hpvr hpv4 hinj (inLen ws f) hP
      have htk : (fun w => pruneSel PT (DecoSel.take PT (DZ (zs w)) (inLen ws f) (pruneSel PT (𝒜.tm (zs w) (σ w))))) =
          fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).take (inLen ws f) (σ w))) :=
        funext fun w => (𝒜.take_tm (zs w) (inLen ws f) (σ w)).symm
      rw [htk] at htake
      have hmove := 𝒜.move4 zs (fun w => topCL code act inProgram outP g ((y w).drop (nVars f)) ρ) μ₁ lamL
        (fun w => (𝒜.A (zs w)).take (inLen ws f) (σ w)) htake hpair hcomm
      have hlet₁ : ∀ w, ((𝒜.A (zs w)).den ((𝒜.A (zs w)).move (topCL code act inProgram outP g ((y w).drop (nVars f)) ρ)
          lamL ((𝒜.A (zs w)).take (inLen ws f) (σ w)))).map Sigma.fst = u := fun w => by
        have hm : ∀ (g : RT.Perms) (l : H) (tw : TSel readers),
            (T.moveSel readers hreaders g l tw).map Sigma.fst = tw.map Sigma.fst :=
          fun g l tw => LiftedLetters.letters_moveSel T readers hreaders g l tw
        rw [(𝒜.A (zs w)).den_move, hm, (𝒜.A (zs w)).den_take, hlen, List.map_take,
          hσ' w, List.take_left' rfl]
      have hof := par4_outOL 𝒜 zs hΓ hpvr hpv4 HoutL J hJc hJt hletW hleaf4 f hf _ off (permLift (outP g) ρ)
        (fun w => (𝒜.A (zs w)).move (topCL code act inProgram outP g ((y w).drop (nVars f)) ρ) lamL
          ((𝒜.A (zs w)).take (inLen ws f) (σ w))) hJf hOs.1 hlet₁ hmove
      -- the input of the right arm
      have hdrop := par4_drop lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        hun hlo hdual hmate hunlo hpos hsd hκ hΓ hpvr hpv4 hinj (inLen ws f) hP
      have hdp : (fun w => pruneSel PT (DecoSel.drop PT (DZ (zs w)) (inLen ws f) (pruneSel PT (𝒜.tm (zs w) (σ w))))) =
          fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).drop (inLen ws f) (σ w))) :=
        funext fun w => (𝒜.drop_tm (zs w) (inLen ws f) (σ w)).symm
      rw [hdp, den_pruneSel] at hdrop
      have hdl : selPerm T untyped ((DecoSel.den PT (DZ (zs 0)) (𝒜.tm (zs 0) (σ 0))).take (inLen ws f)) * μ₁ =
          permLift (inProgram g) ρ := by
        have hfu : inProgram f = wordPerm T.σ u := hinP f hf
        rw [selPerm_eq_map T readers untyped hun, untypeSel_take, List.map_take, ← 𝒜.den_tm, hσ' 0, hlen,
          List.take_left' rfl, ← hfu, hμ₁, e₂]
        simp only [permLift]
        group
      rw [hdl] at hdrop
      have l₂ : ∀ w, ((𝒜.A (zs w)).den ((𝒜.A (zs w)).drop (inLen ws f) (σ w))).map Sigma.fst = u' := fun w => by
        rw [(𝒜.A (zs w)).den_drop, hlen, List.map_drop, hσ' w, List.drop_left' rfl]
      have hog := par4_outOL 𝒜 zs hΓ hpvr hpv4 HoutL J hJc hJt hletW hleaf4 g hg _ _ ρ
        (fun w => (𝒜.A (zs w)).drop (inLen ws f) (σ w)) hJg hOs.2 l₂ hdrop
      -- the concatenation of the outputs
      have hfv : outP f = wordPerm T.σ v := houtP f hf
      have hlf := hletW f hf _ off (permLift (outP g) ρ)
        (fun w => (𝒜.A (zs w)).move (topCL code act inProgram outP g ((y w).drop (nVars f)) ρ) lamL
          ((𝒜.A (zs w)).take (inLen ws f) (σ w))) 0 hJf (hlet₁ 0)
      have hl₁ : permLift (outP (.tensor f g)) ρ = permLift (outP f) (permLift (outP g) ρ) := by
        rw [e₃]
        simp only [permLift]
        group
      rw [hl₁]
      have hcat : (fun w => pruneSel PT (𝒜.tm (zs w) (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL w) (.tensor f g)
          (y w) off ρ (σ w)))) = fun w => .cat
            (pruneSel PT (𝒜.tm (zs w) (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL w) f ((y w).take (nVars f))
              off (permLift (outP g) ρ) ((𝒜.A (zs w)).move (topCL code act inProgram outP g ((y w).drop (nVars f)) ρ) lamL
                ((𝒜.A (zs w)).take (inLen ws f) (σ w))))))
            (pruneSel PT (𝒜.tm (zs w) (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL w) g ((y w).drop (nVars f))
              (off + nWord f) ρ ((𝒜.A (zs w)).drop (inLen ws f) (σ w))))) :=
        funext fun w => 𝒜.cat_tm (zs w) _ _
      rw [hcat]
      refine Par4.cat hof ?_
      rw [den_pruneSel]
      have hl₂ : selPerm T untyped (DecoSel.den PT (DZ (zs 0)) (𝒜.tm (zs 0) (outOL code act inProgram outP ws (𝒜.A (zs 0))
          (HoutL 0) f ((y 0).take (nVars f)) off (permLift (outP g) ρ) ((𝒜.A (zs 0)).move
            (topCL code act inProgram outP g ((y 0).drop (nVars f)) ρ) lamL ((𝒜.A (zs 0)).take (inLen ws f) (σ 0)))))) *
          permLift (outP f) (permLift (outP g) ρ) = permLift (outP g) ρ := by
        rw [selPerm_eq_map T readers untyped hun, ← 𝒜.den_tm, hlf, ← hfv]
        simp only [permLift]
        group
      rw [hl₂]
      exact hog
  | .occ k, _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.occ k) trivial hE y off ρ σ hJs hσ hP
  | .read a, _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.read a) trivial hE y off ρ σ hJs hσ hP
  | .select ls, _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.select ls) trivial hE y off ρ σ hJs hσ hP
  | .table l a b, _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.table l a b) trivial hE y off ρ σ hJs hσ hP
  | .identity w', _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.identity w') trivial hE y off ρ σ hJs hσ hP
  | .cup w', _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.cup w') trivial hE y off ρ σ hJs hσ hP
  | .cap w', _, _, hE, y, off, ρ, σ, hJs, _, hσ, hP => hleaf4 (.cap w') trivial hE y off ρ σ hJs hσ hP

end Walk

end SymPlGH.Record.Direct
