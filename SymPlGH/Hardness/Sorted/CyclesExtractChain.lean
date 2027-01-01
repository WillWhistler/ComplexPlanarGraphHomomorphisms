module

public import SymPlGH.Hardness.Sorted.CyclesExtractTables
public import SymPlGH.Hardness.Sorted.CyclesExtractLink
public import SymPlGH.Hardness.Sorted.CyclesExtractIsing
public import SymPlGH.Hardness.Sorted.CyclesExtractSourceZ
public import SymPlGH.Hardness.Sorted.PolynomialsFactor

/-!
# The value chain of one sample

Lemma 27.12, in the non-adaptive form. The Holant value
of the query of chain length `j + 1` on a checked source, read in `ℂ`, is a
power of two times the `m_g`-th power of the pinned value `Z(2^{j+1})` of
the source instance read in `ℂ` (`holant_queryCodeR_chain`). The steps:
the query value is the cube network value (`holant_queryCode`); the cube
network at the parameters of `g` is a power of the Boolean network with
the one-bit signatures `φ_{c,g}` at the constraints
(`Net.origValue_group_pow`, from a factorization of the incidence network,
`PlaneFactorization`); the Boolean tensors are the tables of the extraction
language read on the cube (`listTable_gate`, `extractionGateTable_ising`);
and the Boolean network is the pinned instance
(`origValue_labelledCode_tiedEdge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core
open SymPlGH.SheetSelector SymPlGH.IsingProbes SymPlGH.Problem.CSP
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}

/-- **Factorization of plane networks over a class with cut binaries**
(for Lemma 27.12): every plane network whose constraint functions are the
Walsh transforms of normalized members has a factorization. -/
def PlaneFactorization : Prop :=
  ∀ {e : ℕ} {G : Type} [Fintype G] (group : Fin e → G) (K : PlaneClass group),
    CutBinaries K → 0 < e →
    ∀ {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]
      (N : Net Lk Cn V), PlaneNet N → ∀ A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ,
      (∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q) →
      (∀ c, NormalFn group (N.ar c) (A c)) → Nonempty (N.Factorization group A)

/-! ### Transport of one-constraint factorizations along arities -/

variable {group : Fin e → G}

/-- A one-constraint factorization at an equal arity and an equal member. -/
def factorOf {m k : ℕ} {T' : Tensor e} (T : Tensor e)
    (F : (oneNet m).Factorization group (fun _ => walshFn m T')) (hk : m = k) (hT : T' = T) :
    (oneNet k).Factorization group (fun _ => walshFn k T) := by
  subst hk
  subst hT
  exact F

/-- Casting the arity of a factorization reindexes its root polynomials. -/
theorem phi_factorOf {m k : ℕ} {T' : Tensor e} (T : Tensor e)
    (F : (oneNet m).Factorization group (fun _ => walshFn m T')) (hk : m = k) (hT : T' = T)
    (g : Net.Grp group) (S : Finset (Fin k)) :
    phi (factorOf T F hk hT) g S = phi F g (S.map (finCongr hk.symm).toEmbedding) := by
  subst hk
  subst hT
  simp [factorOf]

/-- The Walsh transform of the Boolean tensor with transform `φ`, after casting the arity, is `φ`
    of the cast support. -/
theorem walshL_invWalsh1_cast {n k : ℕ} (h : k = n) (φ : Finset (Fin n) → ℂ) (β : Fin k → Cube 1) :
    walshL (List.ofFn β) (invWalsh1 n φ) = φ ((bitSupport β).map (finCongr h).toEmbedding) := by
  subst h
  simp [walshL_invWalsh1]

/-- One-bit signatures vanish on sets of odd size. -/
theorem phi_odd {n : ℕ} {A : (Fin n → Cube e) → ℂ} (hA : NormalFn group n A)
    (F : (oneNet n).Factorization group (fun _ => A)) (g : Net.Grp group) (S : Finset (Fin n))
    (hS : ¬ Even S.card) : phi F g S = 0 := by
  by_contra h
  exact hS ((oneNet_evenSet_iff S).mp
    ((F.coeff_ne_zero_iff (fun _ => hA) g S).mp h))

/-- A Boolean table read on the cube equals a tensor that agrees on lists of its arity. -/
theorem listTable_eq_invWalsh1 {K : Type} [Field K] [CharZero K] (f : K →+* ℂ) {n : ℕ}
    (sig : (Fin n → Fin 2) → K) (φ : Finset (Fin n) → ℂ)
    (h : ∀ x : Fin n → Cube 1, listTable f bitEq1 sig (List.ofFn x) = invWalsh1 n φ (List.ofFn x)) :
    listTable f bitEq1 sig = invWalsh1 n φ := by
  funext l
  by_cases hl : l.length = n
  · have hx : l = List.ofFn fun i : Fin n => l.get (Fin.cast hl.symm i) := by
      apply List.ext_get (by simp [hl])
      intro i h1 h2
      simp
    rw [hx]
    exact h _
  · simp [listTable, invWalsh1, hl]

/-! ### The incidence code of a checked source -/

section Source

variable (P : Presentation 2) (L : WeightedLanguage P.K 2)
  (input : FixedLanguageRawPlanarIncidenceSource P L)

/-- The code of an extraction query is plane. -/
theorem inCode_isPlane : (inCode P L input).IsPlane :=
  labelledCode_isPlane _ _ _ (inCode_eq P L input ▸ input.code_is_plane P L)

/-- The constraint of a right row of the checked code is indexed by the row. -/
theorem rowCon_val (c : Fin (inCode P L input).right.length) :
    (rowCon (inI P L input) (inNum P L input) (inLab P L input) c).val = c.val := by
  set x := Fin.cast (labelledCode_right_length (inI P L input) (inNum P L input) (inLab P L input)) c
  have h := constraintIndex_eq P L input ((inNum P L input).constraintIndex.symm x)
  rw [Equiv.apply_symm_apply] at h
  change ((inNum P L input).constraintIndex.symm x).val = c.val
  rw [← h]
  rfl

/-- The label of a constraint row of the labelled code is the label of its constraint. -/
theorem inCode_rowLabel (hpos : ∀ i, 0 < L.arity i) (c : Fin (inCode P L input).right.length) :
    ((inCode P L input).right.get c).label =
      (input.val.1.labelAt input.property.wellFormed
        (rowCon (inI P L input) (inNum P L input) (inLab P L input) c)).val := by
  have : CharZero P.K := algebraRat.charZero P.K
  have hc : c.val < ((inNum P L input).rawCode (inI P L input)).right.length := by
    have := c.isLt
    simpa [inCode, labelledCode, RawCode.mapRowLabels] using this
  have hget : ((inCode P L input).right.get c).label =
      portLabel (inI P L input) (inNum P L input) (inLab P L input)
        (((inNum P L input).rawCode (inI P L input)).right.get ⟨c.val, hc⟩) := by
    change ((((inNum P L input).rawCode (inI P L input)).right.map fun (row : Row _) =>
      row.mapLabel (fun _ => portLabel (inI P L input) (inNum P L input) (inLab P L input) row))[c.val]'
        (by simpa using hc)).label = _
    rw [List.getElem_map]
    rfl
  rw [hget, portLabel_rawRight]
  have hlen : (((inNum P L input).rawCode (inI P L input)).right.get ⟨c.val, hc⟩).ports.length =
      L.arity (input.val.1.labelAt input.property.wellFormed
        (rowCon (inI P L input) (inNum P L input) (inLab P L input) c)) := by
    have h := rowCon_ar (inI P L input) (inNum P L input) (inLab P L input) c
    have hp := mapRowLabels_right_ports ((inNum P L input).rawCode (inI P L input)) (fun _ => 0)
      (portLabel (inI P L input) (inNum P L input) (inLab P L input)) c
    exact (congrArg List.length hp).symm.trans h
  have hne : (((inNum P L input).rawCode (inI P L input)).right.get ⟨c.val, hc⟩).ports.isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff, hlen]
    exact (hpos _).ne'
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  have hlt : c.val < input.val.1.constraints.length := by
    have := (rowCon (inI P L input) (inNum P L input) (inLab P L input) c).isLt
    rw [rowCon_val] at this
    exact this
  rw [List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, Option.getD_some]
  have hv := rowCon_val P L input c
  change _ = (input.val.1.constraints[(rowCon (inI P L input) (inNum P L input) (inLab P L input) c).val]'
    (by rw [hv]; exact hlt)).label
  simp [hv]

end Source


/-! ### The chain -/

/-- Normalization of a Walsh transform is preserved by casting the arity. -/
theorem normalFn_cast {m k : ℕ} (h : m = k) (T : Tensor e) (hN : NormalFn group m (walshFn m T)) :
    NormalFn group k (walshFn k T) := h ▸ hN

/-- The signature of the Ising binary as a set function. -/
def isingPhi {K : Type} [Field K] (ρ : K) : Finset (Fin 2) → K := fun S =>
  if S = ∅ then 1 else if S = Finset.univ then ρ else 0

section Chain

variable [Fintype G] (C : PlaneClass group) {n : ℕ} {Q : Tensor e}
  (F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q)) (g : Net.Grp group)
  (F₁W : (oneNet 2).Factorization group (fun _ => walshFn 2 (isingT group g.1)))
  (P2 : Presentation 2) (ιB : P2.K →+* ℂ) (φ' : Finset (Fin n) → P2.K) (ρ' : P2.K)

/-- The extraction language of the chain. -/
abbrev chainLang : WeightedLanguage P2.K 2 :=
  extractionLanguageZ P2 φ' ((1 + ρ') / 4) ((1 - ρ') / (1 + ρ'))

variable (input : FixedLanguageRawPlanarIncidenceSource P2 (chainLang P2 φ' ρ'))

/-- The labels of the constraint rows and the arities of the incidence network. -/
theorem chain_label (hn : 0 < n) (c : Fin (inCode P2 (chainLang P2 φ' ρ') input).right.length) :
    (((inCode P2 (chainLang P2 φ' ρ') input).right.get c).label = 0 ∧
        ((inCode P2 (chainLang P2 φ' ρ') input).right.get c).ports.length = 2) ∨
      (((inCode P2 (chainLang P2 φ' ρ') input).right.get c).label = 1 ∧
        ((inCode P2 (chainLang P2 φ' ρ') input).right.get c).ports.length = n) := by
  have : CharZero P2.K := algebraRat.charZero P2.K
  have hpos : ∀ i, 0 < (chainLang P2 φ' ρ').arity i := by
    intro i
    obtain ⟨v, hv⟩ := i
    match v, hv with
    | 0, _ => exact Nat.two_pos
    | 1, _ => exact hn
  have hlab := inCode_rowLabel P2 (chainLang P2 φ' ρ') input hpos c
  have har := rowCon_ar (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input)
    (inLab P2 (chainLang P2 φ' ρ') input) c
  generalize hℓ : input.val.1.labelAt input.property.wellFormed
    (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input)
      (inLab P2 (chainLang P2 φ' ρ') input) c) = ℓ at hlab
  have har' : ((inCode P2 (chainLang P2 φ' ρ') input).right.get c).ports.length =
      (chainLang P2 φ' ρ').arity ℓ := by
    rw [har, ← hℓ]
    rfl
  obtain ⟨v, hv⟩ := ℓ
  match v, hv with
  | 0, _ => exact Or.inl ⟨hlab, har'⟩
  | 1, _ => exact Or.inr ⟨hlab, har'⟩

/-- For positive chain length, the code of the chain language has admissible labels. -/
theorem chain_labelOK (hn : 0 < n) : LabelOK n (inCode P2 (chainLang P2 φ' ρ') input) := by
  intro r hr
  obtain ⟨c, rfl⟩ := List.get_of_mem hr
  exact chain_label P2 φ' ρ' input hn c


include F₁ F₁W in
/-- **The value chain of one sample.** -/
theorem holant_chain [CharZero P2.K] {d : ℕ} [NeZero d] (hcut : CutBinaries C) (he : 0 < e)
    (PF : PlaneFactorization) (hn : 0 < n) (hQ : Q ∈ C.mem n) (hAQ : NormalFn group n (walshFn n Q))
    (hφ : ∀ S, ιB (φ' S) = phi F₁ g S) (hρ : ιB ρ' = phi F₁W g Finset.univ) (hρ1 : 1 + ρ' ≠ 0)
    (F : PlanarCounting.Statement.ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (Pal : Palette F.K d) (B : ℕ) (hP : PaletteShape F cube Pal B group (seedW g.1) (isingW g.1) n Q)
    (hQval : ∀ l : List (Cube e), l.length = n → Q l ∈ coeffField F)
    (hwI : ∀ h t, isingW g.1 h t ∈ coeffField F) (j : ℕ) :
    (2 : ℂ) ^ (mult group g.1 * input.val.1.variableCount) *
        F.complexEmbedding (holant Pal (queryCodeR B (inCode P2 (chainLang P2 φ' ρ') input)
          (labelledCode_left_count _ _ _) (j + 1))) =
      ((1 / 2 : ℂ) ^ e) ^ input.val.1.scopeEntryCount * (2 : ℂ) ^ (e * input.val.1.variableCount) *
        ((2 : ℂ) ^ input.val.1.scopeEntryCount *
          ιB (zeroPinnedValue (inI P2 (chainLang P2 φ' ρ') input) ((2 : P2.K) ^ (j + 1)))) ^
            mult group g.1 := by
  set Ω := inCode P2 (chainLang P2 φ' ρ') input
  have hL := labelledCode_left_count (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input)
  have hR := labelledCode_right_count (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input)
  set N := incNet Ω hL hR
  have hlab := chain_label P2 φ' ρ' input hn
  let Qt : Fin Ω.right.length → Tensor e := fun c => conTensor group (isingW g.1) Q (Ω.right.get c).label
  let A : (c : Fin Ω.right.length) → (Fin (N.ar c) → Cube e) → ℂ := fun c => walshFn (N.ar c) (Qt c)
  have hQt0 : ∀ c, (Ω.right.get c).label = 0 → isingT group g.1 = Qt c := fun c h => by
    simp only [Qt, conTensor, h, ↓reduceIte, isingT]
  have hQt1 : ∀ c, (Ω.right.get c).label = 1 → Q = Qt c := fun c h => by
    simp only [Qt, conTensor, h, one_ne_zero, ↓reduceIte]
  have hmem : ∀ c, ∃ Q' ∈ C.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q' := by
    intro c
    refine ⟨Qt c, ?_, rfl⟩
    rcases hlab c with ⟨h0, h2⟩ | ⟨h1, hn'⟩
    · rw [← hQt0 c h0]
      change isingT group g.1 ∈ C.mem (Ω.right.get c).ports.length
      rw [h2]
      exact isingT_mem C g.1
    · rw [← hQt1 c h1]
      change Q ∈ C.mem (Ω.right.get c).ports.length
      rw [hn']
      exact hQ
  have hAn : ∀ c, NormalFn group (N.ar c) (A c) := by
    intro c
    rcases hlab c with ⟨h0, h2⟩ | ⟨h1, hn'⟩
    · have h := normalFn_cast (group := group) h2.symm (isingT group g.1) (normalFn_isingT C g.1)
      change NormalFn group (Ω.right.get c).ports.length (walshFn _ (Qt c))
      rw [← hQt0 c h0]
      exact h
    · have h := normalFn_cast (group := group) hn'.symm Q hAQ
      change NormalFn group (Ω.right.get c).ports.length (walshFn _ (Qt c))
      rw [← hQt1 c h1]
      exact h
  have hplane := inCode_isPlane P2 (chainLang P2 φ' ρ') input
  obtain ⟨Fnet⟩ := PF group C hcut he N (incPlaneNet Ω hL hR hplane) A hmem hAn
  have hlab1 : ∀ c, (Ω.right.get c).label ≠ 0 →
      (Ω.right.get c).label = 1 ∧ (Ω.right.get c).ports.length = n := fun c h0 => by
    rcases hlab c with ⟨h0', _⟩ | h1
    · exact absurd h0' h0
    · exact h1
  have hlab0 : ∀ c, (Ω.right.get c).label = 0 → (Ω.right.get c).ports.length = 2 := fun c h0 => by
    rcases hlab c with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · rw [h0] at h1; exact absurd h1 zero_ne_one
  let F1 : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c) := fun c =>
    if h0 : (Ω.right.get c).label = 0 then
      factorOf (Qt c) F₁W (hlab0 c h0).symm (hQt0 c h0)
    else factorOf (Qt c) F₁ (hlab1 c h0).2.symm (hQt1 c (hlab1 c h0).1)
  let Bt : Fin Ω.right.length → Tensor 1 := fun c =>
    listTable ιB bitEq1 ((inI P2 (chainLang P2 φ' ρ') input).signature (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input)
      (inLab P2 (chainLang P2 φ' ρ') input) c))
  have hpos : ∀ i, 0 < (chainLang P2 φ' ρ').arity i := by
    intro i
    obtain ⟨v, hv⟩ := i
    match v, hv with
    | 0, _ => exact Nat.two_pos
    | 1, _ => exact hn
  have hφW : ∀ S, ιB (isingPhi ρ' S) = phi F₁W g S := by
    have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by decide
    have hW := normalFn_isingT C g.1
    have huniv : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
    intro S
    rcases hS S with rfl | rfl | rfl | rfl
    · simp [isingPhi, phi_empty]
    · rw [phi_odd (A := walshFn 2 (isingT group g.1)) hW F₁W g {0} (by decide)]
      simp [isingPhi]
    · rw [phi_odd (A := walshFn 2 (isingT group g.1)) hW F₁W g {1} (by decide)]
      simp [isingPhi]
    · simp [isingPhi, huniv, hρ]
  have hB : ∀ c (β : Fin (N.ar c) → Cube 1),
      walshL (List.ofFn β) (Bt c) = phi (F1 c) g (Finset.univ.filter fun k => β k 0 = true) := by
    intro c β
    have hℓv := inCode_rowLabel P2 (chainLang P2 φ' ρ') input hpos c
    by_cases h0 : (Ω.right.get c).label = 0
    · have hℓ : input.val.1.labelAt input.property.wellFormed
          (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input) c) = ⟨0, Nat.zero_lt_two⟩ :=
        Fin.ext (by rw [← hℓv]; exact h0)
      have hBt : Bt c = invWalsh1 2 (phi F₁W g) := by
        change listTable ιB bitEq1 ((chainLang P2 φ' ρ').signature (input.val.1.labelAt input.property.wellFormed
          (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input) c))) = _
        rw [hℓ]
        have huniv : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
        have htab : listTable ιB bitEq1 ((chainLang P2 φ' ρ').signature ⟨0, Nat.zero_lt_two⟩) =
            listTable ιB bitEq1 (extractionGateTable (isingPhi ρ')) := by
          change listTable ιB bitEq1 (fun x : Fin 2 → Fin 2 =>
            scaledIsingBinaryTable P2 ((1 + ρ') / 4) ((1 - ρ') / (1 + ρ')) (x 0) (x 1)) = _
          congr 1
          funext x
          exact (extractionGateTable_ising P2 (isingPhi ρ') ρ' hρ1 (by simp [isingPhi])
            (by simp [isingPhi]) (by simp [isingPhi]) (by simp [isingPhi, huniv]) x).symm
        rw [htab]
        exact listTable_eq_invWalsh1 ιB _ _ (listTable_gate ιB (isingPhi ρ') (phi F₁W g) hφW)
      rw [hBt]
      refine (walshL_invWalsh1_cast (k := N.ar c) (hlab0 c h0) _ β).trans ?_
      simp only [F1, h0, ↓reduceDIte]
      exact (phi_factorOf _ _ _ _ g _).symm
    · have hℓ : input.val.1.labelAt input.property.wellFormed
          (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input) c) = ⟨1, Nat.one_lt_two⟩ :=
        Fin.ext (by rw [← hℓv]; exact (hlab1 c h0).1)
      have hBt : Bt c = invWalsh1 n (phi F₁ g) := by
        change listTable ιB bitEq1 ((chainLang P2 φ' ρ').signature (input.val.1.labelAt input.property.wellFormed
          (rowCon (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input) (inLab P2 (chainLang P2 φ' ρ') input) c))) = _
        rw [hℓ]
        exact listTable_eq_invWalsh1 ιB _ _ (listTable_gate ιB φ' (phi F₁ g) hφ)
      rw [hBt]
      refine (walshL_invWalsh1_cast (k := N.ar c) (hlab1 c h0).2 _ β).trans ?_
      simp only [F1, h0, ↓reduceDIte]
      exact (phi_factorOf _ _ _ _ g _).symm
  have hpow := Net.origValue_group_pow (N := N) Qt (A := A) (fun c α => rfl) hAn Fnet F1 g Bt hB
    (fun _ => (2 : ℂ) ^ (j + 1))
  have hq := holant_queryCode F cube Pal B group g.1 (isingW g.1) n Q Ω hL hR hP
    (chain_labelOK P2 φ' ρ' input hn) hQval hwI j
  have hz := origValue_labelledCode_tiedEdge ιB bitEq1 (inI P2 (chainLang P2 φ' ρ') input) (inNum P2 (chainLang P2 φ' ρ') input)
    (inLab P2 (chainLang P2 φ' ρ') input) ((2 : P2.K) ^ (j + 1)) Bt (fun _ _ => rfl)
  have h1 : (fun _ : Fin Ω.edgeCount => tiedEdge group (pinW g.1 ((2 : ℂ) ^ (j + 1)))) =
      (fun b => tiedEdge group (fun h t =>
        if t then Net.groupParams g.1 (fun _ : Fin Ω.edgeCount => (2 : ℂ) ^ (j + 1)) (b, h) else 1)) := rfl
  have h2 : (fun _ : Fin Ω.edgeCount => tiedEdge bitGroup
        (fun _ t => if t then ιB ((2 : P2.K) ^ (j + 1)) else 1)) =
      (fun b => tiedEdge bitGroup (fun _ t =>
        if t then (fun _ : Fin Ω.edgeCount => (2 : ℂ) ^ (j + 1)) b else 1)) := by
    have h2' : ιB ((2 : P2.K) ^ (j + 1)) = (2 : ℂ) ^ (j + 1) := by rw [map_pow, map_ofNat]
    simp only [h2']
  have hpow' : (2 : ℂ) ^ (mult group g.1 * N.dualCount) *
        N.origValue Qt (fun _ => tiedEdge group (pinW g.1 ((2 : ℂ) ^ (j + 1)))) =
      (2 : ℂ) ^ (e * N.dualCount) * N.origValue Bt (fun _ => tiedEdge bitGroup
        (fun _ t => if t then ιB ((2 : P2.K) ^ (j + 1)) else 1)) ^ mult group g.1 := by
    rw [h1, h2]
    exact hpow
  have hR' : N.dualCount = input.val.1.variableCount := by
    have h0 : (Finset.univ.filter fun b => (N.src b).isRight).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      simp [N, incNet]
    simp only [Net.dualCount, h0, add_zero, Fintype.card_fin]
    rw [labelledCode_left_length]
    exact Fintype.card_fin _
  have hS := raw_zero_pin_port_count (chainLang P2 φ' ρ') input.val.1 input.property.wellFormed
  have hE : Ω.edgeCount = input.val.1.scopeEntryCount := by
    rw [← hS]
    exact (inNum P2 (chainLang P2 φ' ρ') input).edgeCount (inI P2 (chainLang P2 φ' ρ') input)
  rw [holant_queryCodeR, hq, show ((1 / 2 : ℂ) ^ e) ^ Ω.edgeCount =
    ((1 / 2 : ℂ) ^ e) ^ input.val.1.scopeEntryCount by rw [hE]]
  have hz' : N.origValue Bt (fun _ => tiedEdge bitGroup
      (fun _ t => if t then ιB ((2 : P2.K) ^ (j + 1)) else 1)) =
      2 ^ input.val.1.scopeEntryCount *
        ιB (zeroPinnedValue (inI P2 (chainLang P2 φ' ρ') input) ((2 : P2.K) ^ (j + 1))) := by
    rw [← hS]
    exact hz
  calc (2 : ℂ) ^ (mult group g.1 * input.val.1.variableCount) *
        (((1 / 2 : ℂ) ^ e) ^ input.val.1.scopeEntryCount *
          N.origValue Qt (fun _ => tiedEdge group (pinW g.1 ((2 : ℂ) ^ (j + 1)))))
        = ((1 / 2 : ℂ) ^ e) ^ input.val.1.scopeEntryCount *
          ((2 : ℂ) ^ (mult group g.1 * N.dualCount) *
            N.origValue Qt (fun _ => tiedEdge group (pinW g.1 ((2 : ℂ) ^ (j + 1))))) := by
          rw [hR']; ring
      _ = _ := by rw [hpow', hz', hR']; ring


end Chain


end SymPlGH.Hardness.Sorted.Cycles.Extract
