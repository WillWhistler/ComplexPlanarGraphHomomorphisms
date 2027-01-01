module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox

/-!
# The box of a closed tree as a state (Lemma 14.40, Lemma 14.22)

A **state** is a tangle with no source letters; its specification (`SSpec`) pairs its target places by a partial
partner map, the others with ends. The box of a closed tree is a state built in steps: the base vector of the wire
applied to the expansion of the tree (`sspec_apply`), the regrouping composing a state with an identity
(`sspec_ident`), and a cup placed among its target places (`sspec_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section State

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- **The specification of a state**: a tangle with no source letters, its `len` target places paired by `part`
(`none`: with an end). -/
def SSpec (ws : WordProgram) (e : CExpr S) (o len : ℕ) (part : ℕ → Option ℕ) : Prop :=
  ∃ π, Tangle ws e o π ∧ (runSrc ws e o).length = 0 ∧ (runTgt ws e o).length = len ∧
    ∀ k, k < len → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x)

theorem SSpec.congr {e : CExpr S} {o len len' : ℕ} {part part' : ℕ → Option ℕ} (h : SSpec ws e o len part)
    (hl : len = len') (hp : ∀ k, k < len → part k = part' k) : SSpec ws e o len' part' := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  refine ⟨π, h1, h2, h3.trans hl, fun k hk => ?_⟩
  have hk' : k < len := hl ▸ hk
  rw [← hp k hk']
  exact h4 k hk'

/-- A target place of a state is paired with a target place or an end, never with a source place. -/
theorem sspec_notS {e : CExpr S} {o : ℕ} {π : TPt → TPt} (h : Tangle ws e o π) (hs : (runSrc ws e o).length = 0)
    {k : ℕ} (hk : k < (runTgt ws e o).length) : (π (.t k)).NotS := by
  rcases notS_or (π (.t k)) with h1 | ⟨j, hj⟩
  · exact h1
  · have hv := h.valid (.t k) hk
    rw [hj] at hv
    have : j < 0 := by rw [← hs]; exact hv
    omega

/-- **A map applied to a state whose targets all go to ends**: the base vector applied to the expansion of a tree. -/
theorem sspec_apply (base det : CExpr S) (o nN m : ℕ) (part : ℕ → Option ℕ)
    (hB : ∃ π, Tangle ws base o π ∧ (runSrc ws base o).length = 0 ∧ (runTgt ws base o).length = nN ∧
      ∀ b, ∃ x, π (.t b) = .e x)
    (hD : ∃ π, Tangle ws det (o + leafCount base) π ∧ (runSrc ws det (o + leafCount base)).length = nN ∧
      (runTgt ws det (o + leafCount base)).length = m ∧ (∀ i, i < nN → ∃ x, π (.s i) = .e x) ∧
      ∀ k, k < m → (match part k with
        | some k' => π (.t k) = .t k'
        | none => ∃ x, π (.t k) = .e x)) :
    SSpec ws (.comp base det) o m part := by
  obtain ⟨πB, hBt, hBs, hBtl, hBe⟩ := hB
  obtain ⟨πD, hDt, hDs, hDtl, hDe, hDp⟩ := hD
  have hE := Tangle.comp hBt hDt (by rw [hBtl, hDs]) (Or.inl fun k _ => by obtain ⟨x, hx⟩ := hBe k; rw [hx]; trivial)
  refine ⟨_, hE, hBs, hDtl, fun k hk => ?_⟩
  have hns : (πD (.t k)).NotS := by
    rcases notS_or (πD (.t k)) with h1 | ⟨j, hj⟩
    · exact h1
    · have hv := hDt.valid (.t k) (show k < _ by rw [hDtl]; exact hk)
      rw [hj] at hv
      obtain ⟨x, hx⟩ := hDe j (by rw [← hDs]; exact hv)
      have := hDt.invol (.t k) (show k < _ by rw [hDtl]; exact hk)
      rw [hj, hx] at this; cases this
  have e : tangleCompPi (o + leafCount base) πB πD (.t k) = πD (.t k) := by
    show tangleCompG πB πD (.t k) = _
    rw [tangleCompG_of_notS hns]
  have h3 := hDp k hk
  revert h3
  cases part k with
  | none => intro h3; obtain ⟨x, hx⟩ := h3; exact ⟨x, by rw [e, hx]⟩
  | some k' => intro h3; show _ = _; rw [e, h3]

/-- **A state composed with an identity** pairing each place of its source with the same place of its target keeps its
pairing (the regrouping of a box). -/
theorem sspec_ident (x idc : CExpr S) (o len : ℕ) (part : ℕ → Option ℕ) (hx : SSpec ws x o len part)
    (hI : ∃ π, Tangle ws idc (o + leafCount x) π ∧ (runSrc ws idc (o + leafCount x)).length = len ∧
      (runTgt ws idc (o + leafCount x)).length = len ∧ ∀ i, i < len → π (.s i) = .t i) :
    SSpec ws (.comp x idc) o len part := by
  obtain ⟨πx, hxt, hxs, hxtl, hxp⟩ := hx
  obtain ⟨πI, hIt, hIs, hItl, hIi⟩ := hI
  have iI : ∀ i, i < len → πI (.t i) = .s i := fun i hi => by
    rw [← hIi i hi, hIt.invol (.s i) (show i < _ by rw [hIs]; exact hi)]
  have hE := Tangle.comp hxt hIt (by rw [hxtl, hIs]) (Or.inr fun k hk => by
    rw [hIs] at hk; rw [hIi k hk]; trivial)
  refine ⟨_, hE, hxs, hItl, fun k hk => ?_⟩
  have h3 := hxp k hk
  revert h3
  cases hp : part k with
  | none =>
    intro h3; obtain ⟨y, hy⟩ := h3
    refine ⟨y, ?_⟩
    show tangleCompG πx πI (.t k) = _
    rw [tangleCompG_of_s (iI k hk) (by rw [hy]; trivial), hy]
  | some k' =>
    intro h3
    have hk' : k' < len := by
      have := hxt.valid (.t k) (show k < _ by rw [hxtl]; exact hk); rw [h3] at this; rw [← hxtl]; exact this
    show tangleCompG πx πI (.t k) = _
    rw [tangleCompG_of_st (iI k hk) h3, hIi k' hk']

end State

section Cup

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The new place of an old target place when a cup of `L` letters is placed after the first `A` places. -/
def cupShift (A L k : ℕ) : ℕ := if k < A then k else k + 2 * L

/-- The pairing of the target places after a cup of `L` letters is placed after the first `A` places. -/
def cupPart (A L : ℕ) (part : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  if k < A then (part k).map (cupShift A L)
  else if k < A + 2 * L then some (2 * A + 2 * L - 1 - k)
  else (part (k - 2 * L)).map (cupShift A L)

/-- **A cup placed among the target places of a state**: between the ports `c1` and `c2`. -/
theorem sspec_placeCup (x : CExpr P.R.signature) (c1 c2 : List (ℕ × Bool)) (Q : ℕ × Bool) (o : ℕ)
    (part : ℕ → Option ℕ)
    (hx : SSpec (Cat.plusProgram ws) x o (portsLenT (Cat.plusProgram ws) c1 + portsLenT (Cat.plusProgram ws) c2) part) :
    SSpec (Cat.plusProgram ws) (.comp x (.tensor (Cat.idPorts ws c1) (.tensor (.cup Q) (Cat.idPorts ws c2)))) o
      (portsLenT (Cat.plusProgram ws) c1 + 2 * (portWordAt (Cat.plusProgram ws) Q).length +
        portsLenT (Cat.plusProgram ws) c2)
      (cupPart (portsLenT (Cat.plusProgram ws) c1) (portWordAt (Cat.plusProgram ws) Q).length part) := by
  set A := portsLenT (Cat.plusProgram ws) c1 with hA
  set B := portsLenT (Cat.plusProgram ws) c2 with hB
  set L := (portWordAt (Cat.plusProgram ws) Q).length with hL
  obtain ⟨πx, hxt, hxs, hxtl, hxp⟩ := hx
  set og := o + leafCount x
  obtain ⟨π1, h1, h1s, h1t, -, h1i⟩ := tangle_idPorts (Cat := Cat) (ws := ws) og c1
  obtain ⟨π2, h2, h2s, h2t, -, h2i⟩ := tangle_idPorts (Cat := Cat) (ws := ws)
    (og + leafCount (Cat.idPorts ws c1) + leafCount (CExpr.cup (S := P.R.signature) Q)) c2
  have hCg := (tangle_cup (S := P.R.signature) (ws := Cat.plusProgram ws) Q (og + leafCount (Cat.idPorts ws c1))).tensor h2
  have hg := h1.tensor hCg
  rw [src_cup_length, tgt_cup_length] at hCg hg
  rw [h1s, h1t] at hg
  set πg := tensorTPi A A (og + leafCount (Cat.idPorts ws c1)) π1
    (tensorTPi 0 (2 * L) (og + leafCount (Cat.idPorts ws c1) + leafCount (CExpr.cup (S := P.R.signature) Q))
      (cupTPi L) π2) with hπg
  have i1 : ∀ i, i < A → π1 (.t i) = .s i := fun i hi => by
    rw [← h1i i hi, h1.invol (.s i) (show i < _ by rw [h1s]; exact hi)]
  have i2 : ∀ i, i < B → π2 (.t i) = .s i := fun i hi => by
    rw [← h2i i hi, h2.invol (.s i) (show i < _ by rw [h2s]; exact hi)]
  have gs : ∀ i, i < A + B → πg (.s i) = .t (cupShift A L i) := fun i hi => by
    simp only [hπg, tensorTPi, cupShift]
    split
    · next h => rw [h1i i h]
    · next h =>
      simp only [show ¬ i - A < 0 by omega, ↓reduceIte, Nat.sub_zero, h2i (i - A) (by omega), TPt.shift]
      congr 1; omega
  have gt1 : ∀ k, k < A → πg (.t k) = .s k := fun k hk => by simp only [hπg, tensorTPi, hk, ↓reduceIte, i1 k hk]
  have gt2 : ∀ k, A ≤ k → k < A + 2 * L → πg (.t k) = .t (2 * A + 2 * L - 1 - k) := fun k h1' h2' => by
    simp only [hπg, tensorTPi, show ¬ k < A by omega, ↓reduceIte, show k - A < 2 * L by omega, cupTPi, TPt.shift]
    congr 1; omega
  have gt3 : ∀ k, A + 2 * L ≤ k → k < A + 2 * L + B → πg (.t k) = .s (k - 2 * L) := fun k h1' h2' => by
    simp only [hπg, tensorTPi, show ¬ k < A by omega, ↓reduceIte, show ¬ k - A < 2 * L by omega,
      i2 (k - A - 2 * L) (by omega), TPt.shift]
    congr 1; omega
  have hgs : (runSrc (Cat.plusProgram ws) (CExpr.tensor (Cat.idPorts ws c1)
      (.tensor (.cup Q) (Cat.idPorts ws c2))) og).length = A + B := by
    show (runSrc _ (Cat.idPorts ws c1) og ++ (runSrc _ (CExpr.cup (S := P.R.signature) Q) _ ++
      runSrc _ (Cat.idPorts ws c2) _)).length = _
    rw [List.length_append, List.length_append, h1s, src_cup_length, h2s]; omega
  have hgt : (runTgt (Cat.plusProgram ws) (CExpr.tensor (Cat.idPorts ws c1)
      (.tensor (.cup Q) (Cat.idPorts ws c2))) og).length = A + 2 * L + B := by
    show (runTgt _ (Cat.idPorts ws c1) og ++ (runTgt _ (CExpr.cup (S := P.R.signature) Q) _ ++
      runTgt _ (Cat.idPorts ws c2) _)).length = _
    rw [List.length_append, List.length_append, h1t, tgt_cup_length, h2t]; omega
  have hE := Tangle.comp hxt hg (by rw [hxtl, hgs]) (Or.inr fun k hk => by
    rw [hgs] at hk; rw [gs k hk]; trivial)
  refine ⟨_, hE, hxs, hgt, fun k hk => ?_⟩
  have back : ∀ j, j < A + B → (match part j with
      | some k' => tangleCompG πx πg (.t (cupShift A L j)) = .t (cupShift A L k')
      | none => ∃ y, tangleCompG πx πg (.t (cupShift A L j)) = .e y) := by
    intro j hj
    have hgj : πg (.t (cupShift A L j)) = .s j := by
      unfold cupShift; split
      · next h => exact gt1 j h
      · next h => rw [gt3 _ (by omega) (by omega)]; congr 1; omega
    have h3 := hxp j (by omega)
    revert h3
    cases part j with
    | none =>
      intro h3; obtain ⟨y, hy⟩ := h3
      exact ⟨y, by rw [tangleCompG_of_s hgj (by rw [hy]; trivial), hy]⟩
    | some k' =>
      intro h3
      have hk' : k' < A + B := by
        have := hxt.valid (.t j) (show j < _ by rw [hxtl]; omega); rw [h3] at this; rw [← hxtl]; exact this
      rw [tangleCompG_of_st hgj h3, gs k' hk']
  show (match cupPart A L part k with
    | some k' => tangleCompG πx πg (.t k) = .t k'
    | none => ∃ y, tangleCompG πx πg (.t k) = .e y)
  by_cases h1' : k < A
  · have e : cupShift A L k = k := by simp [cupShift, h1']
    have := back k (by omega)
    rw [e] at this
    simp only [cupPart, h1', ↓reduceIte]
    revert this
    cases part k with
    | none => exact id
    | some k' => exact id
  · by_cases h2' : k < A + 2 * L
    · simp only [cupPart, h1', h2', ↓reduceIte]
      rw [tangleCompG_of_notS (by rw [gt2 k (by omega) h2']; trivial), gt2 k (by omega) h2']
    · have e : cupShift A L (k - 2 * L) = k := by simp only [cupShift, show ¬ k - 2 * L < A by omega, ↓reduceIte]; omega
      have := back (k - 2 * L) (by omega)
      rw [e] at this
      simp only [cupPart, h1', h2', ↓reduceIte]
      revert this
      cases part (k - 2 * L) with
      | none => exact id
      | some k' => exact id

/-- **The identity on the strings of a nonempty list of nodes is the identity on their ports.** -/
theorem identChainE_eq_idPorts_ne : ∀ qs : List ℕ, qs ≠ [] →
    Cat.identChainE ws qs = Cat.idPorts ws (qs.map fun q => (Cat.flatAddr ws q, false))
  | [], h => absurd rfl h
  | [_], _ => rfl
  | q :: q' :: qs, _ => by
    simp only [PlusCatalogue.identChainE, List.map_cons, PlusCatalogue.idPorts]
    rw [identChainE_eq_idPorts_ne (q' :: qs) (List.cons_ne_nil _ _)]
    rfl

/-- **The regrouping keeps the specification of a state**, when the strings of the entries have as many letters as
its target. -/
theorem sspec_regroup (x : CExpr P.R.signature) (qs : List ℕ) (hq : qs ≠ []) (o len : ℕ) (part : ℕ → Option ℕ)
    (hx : SSpec (Cat.plusProgram ws) x o len part)
    (hl : portsLenT (Cat.plusProgram ws) (qs.map fun q => (Cat.flatAddr ws q, false)) = len) :
    SSpec (Cat.plusProgram ws) (.comp x (Cat.identChainE ws qs)) o len part := by
  rw [identChainE_eq_idPorts_ne qs hq]
  refine sspec_ident x _ o len part hx ?_
  obtain ⟨π, h1, h2, h3, -, h4⟩ := tangle_idPorts (Cat := Cat) (ws := ws) (o + leafCount x)
    (qs.map fun q => (Cat.flatAddr ws q, false))
  rw [hl] at h2 h3 h4
  exact ⟨π, h1, h2, h3, h4⟩

end Cup

end SymPlGH.Paper.Section14Record
