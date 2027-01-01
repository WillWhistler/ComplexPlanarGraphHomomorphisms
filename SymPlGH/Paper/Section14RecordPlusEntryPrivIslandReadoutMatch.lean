module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafHalf
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitAlign

/-!
# The listed readouts of a tree and the decoder leaves of its enlarged tree (Section 14.10, Lemma 14.47;
Lemma 14.37)

A tree and an enlarged tree have their readouts matched (`ReadMatch`) when they have targets of the same length, every
variable of the tree lies in a local tensor and every variable of the enlarged tree in a decoder, they have as many
listed readouts as decoders, and every listed readout on the frontier of the tree, the `m`-th one in the order of the
variables, has the decoder leaf of the `m`-th decoder at the same place of the target of the enlarged tree, with the
variables of the decoders before it ahead of it (`DecAt`). A listed readout and a decoder leaf are matched
(`readMatch_leaf`); so are a crossing node and an enlarged strip around matched trees (`readMatch_strip`), the product
of two pairs of matched trees (`readMatch_prod`), and the regrouping of a product of three trees (`readMatch_reassoc`);
hence the forests built of matched trees (`readMatch_forest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Defs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws ws' : WordProgram) {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (fc : Fin R₀.signature.coupons → Bool)
  (LG : CExpr R₀.signature → ℕ → Prop)

/-- **A listed readout with its legs**: a local tensor of a coupon that is not forced, with its unit. -/
def IsRU (R : CExpr R₀.signature) (u : WrapUnit R₀.signature) : Prop :=
  ∃ (f : CExpr R₀.signature) (k : Fin R₀.signature.coupons) (g : CExpr R₀.signature),
    R = .comp f (.comp (.occ k) g) ∧ isLegChain f = true ∧ isLegChain g = true ∧ fc k = false ∧
      u = (k, chainFlags f, chainFlags g)

/-- **The first variable of the `m`-th decoder**: the variables of the decoders before it. -/
def decOff (D : List (Fin R₀.signature.coupons × ℕ)) (m : ℕ) : ℕ := ((D.take m).map fun u => u.2 + 1).sum

/-- **The decoder leaf of the `m`-th decoder at the place `p` of the target**, reading `n` letters. -/
def DecAt (e : CExpr R₀.signature) (m p n : ℕ) : Prop :=
  ∃ (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool) (oD iD vbD : ℕ),
    PosAt e (decoderLeafC kd pV pw pe pa l p₁ p₀) oD iD vbD ∧ TgtAt ws' e (decoderLeafC kd pV pw pe pa l p₁ p₀) oD p ∧
    (decoderUnits e)[m]? = some (kd, n) ∧ vbD = decOff (decoderUnits e) m ∧
    LG (decoderLeafC kd pV pw pe pa l p₁ p₀) n

/-- **A tree and an enlarged tree with their readouts matched.** -/
def ReadMatch (F e : CExpr R₀.signature) : Prop :=
  (runTgt ws F 0).length = (runTgt ws' e 0).length ∧ ((wrapUnits F).map WrapUnit.nVars).sum = nVars F ∧
    ((decoderUnits e).map fun u => u.2 + 1).sum = nVars e ∧
    (readoutUnits fc 0 (wrapUnits F)).length = (decoderUnits e).length ∧
    ∀ (ρ : H) (R : CExpr R₀.signature) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ) (u : WrapUnit R₀.signature),
      TgtIn ws outP F ρ R oR iR vbR ρR pR → IsRU fc R u →
      ∃ m, (readoutUnits fc 0 (wrapUnits F))[m]? = some (vbR, u) ∧ DecAt ws' LG e m pR u.2.2.length

end Defs

section Lemmas

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws ws' : WordProgram} {H : Type} [Group H]
  {outP : CExpr R₀.signature → H} {fc : Fin R₀.signature.coupons → Bool}
  {LG : CExpr R₀.signature → ℕ → Prop}

theorem readoutUnits_shift0 (k : ℕ) (U : List (WrapUnit R₀.signature)) :
    readoutUnits fc k U = (readoutUnits fc 0 U).map fun p => (p.1 + k, p.2) := by
  simpa using readoutUnits_shift fc k 0 U

theorem readoutUnits_bound : ∀ (off : ℕ) (U : List (WrapUnit R₀.signature)) (q : ℕ × WrapUnit R₀.signature),
    q ∈ readoutUnits fc off U → off ≤ q.1 ∧ q.1 + q.2.nVars ≤ off + (U.map WrapUnit.nVars).sum
  | off, [], q, h => by simp [readoutUnits] at h
  | off, u :: U, q, h => by
      simp only [readoutUnits, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h
        · simp only [List.mem_singleton] at h
          subst h
          simp only [List.map_cons, List.sum_cons]
          omega
      · have := readoutUnits_bound (off + u.nVars) U q h
        simp only [List.map_cons, List.sum_cons]
        omega

theorem wrapUnit_nVars_pos (u : WrapUnit R₀.signature) : 1 ≤ u.nVars := by
  simp only [WrapUnit.nVars]; omega

theorem readoutUnits_unit {k : Fin R₀.signature.coupons} {a b : List Bool} (hk : fc k = true) (off : ℕ) :
    readoutUnits fc off [(k, a, b)] = [] := by
  simp [readoutUnits, hk]

theorem decOff_append_left (D₁ D₂ : List (Fin R₀.signature.coupons × ℕ)) {m : ℕ} (hm : m ≤ D₁.length) :
    decOff (D₁ ++ D₂) m = decOff D₁ m := by
  simp [decOff, List.take_append_of_le_length hm]

theorem decOff_append_right (D₁ D₂ : List (Fin R₀.signature.coupons × ℕ)) (m : ℕ) :
    decOff (D₁ ++ D₂) (D₁.length + m) = (D₁.map fun u => u.2 + 1).sum + decOff D₂ m := by
  unfold decOff
  rw [List.take_length_add_append, List.map_append, List.sum_append]

theorem not_isRU_tensor {f g : CExpr R₀.signature} {u : WrapUnit R₀.signature} : ¬ IsRU fc (.tensor f g) u := by
  rintro ⟨_, _, _, h, -⟩; cases h

theorem not_isRU_comp_tensor {f g h : CExpr R₀.signature} {u : WrapUnit R₀.signature} :
    ¬ IsRU fc (.comp f (.tensor g h)) u := by
  rintro ⟨_, _, _, e, -⟩; cases e

theorem not_isRU_comp_comp_tensor {f g h h' : CExpr R₀.signature} {u : WrapUnit R₀.signature} :
    ¬ IsRU fc (.comp f (.comp (.tensor g h) h')) u := by
  rintro ⟨_, _, _, e, -⟩; cases e

theorem not_isRU_comp_comp_table {f h : CExpr R₀.signature} {l : ℕ} {s t : ℕ × Bool} {u : WrapUnit R₀.signature} :
    ¬ IsRU fc (.comp f (.comp (.table l s t) h)) u := by
  rintro ⟨_, _, _, e, -⟩; cases e

theorem not_isRU_comp_table {l : ℕ} {s t : ℕ × Bool} {h : CExpr R₀.signature} {u : WrapUnit R₀.signature} :
    ¬ IsRU fc (.comp (.table l s t) h) u := by
  rintro ⟨_, _, g, e, hf, -⟩
  cases e
  simp [isLegChain] at hf

theorem not_isRU_leaf {R : CExpr R₀.signature} (hR : ∀ f g, R ≠ .comp f g) {u : WrapUnit R₀.signature} :
    ¬ IsRU fc R u := by
  rintro ⟨f, k, g, e, -⟩; exact hR _ _ e

/-- The only subterm on the frontier of a chain of legs that is a composite: none. -/
theorem tgtIn_legChain_not_comp : ∀ {g : CExpr R₀.signature}, isLegChain g = true →
    ∀ {ρ : H} {R : CExpr R₀.signature} {o i vb : ℕ} {ρR : H} {p : ℕ}, TgtIn ws outP g ρ R o i vb ρR p →
      ∀ f f', R ≠ .comp f f'
  | .identity _, _, ρ, R, o, i, vb, ρR, p, h => by
      cases h
      intro f f' e; cases e
  | .tensor l rest, hg, ρ, R, o, i, vb, ρR, p, h => by
      simp only [isLegChain, Bool.and_eq_true] at hg
      cases h with
      | refl => intro f f' e; cases e
      | tens_l h =>
          have hl : (∀ f g, l ≠ .comp f g) ∧ ∀ f g, l ≠ .tensor f g := by
            have := hg.1
            cases l <;> simp_all [legPiece]
          have hR : ∀ f f', R ≠ .comp f f' := by
            cases l <;> simp_all [legPiece] <;> cases h <;> simp
          exact hR
      | tens_r h => exact tgtIn_legChain_not_comp hg.2 h
  | .comp _ _, hg, _, _, _, _, _, _, _, _ => by simp [isLegChain] at hg
  | .occ _, hg, _, _, _, _, _, _, _, _ | .read _, hg, _, _, _, _, _, _, _, _
  | .select _, hg, _, _, _, _, _, _, _, _ | .table _ _ _, hg, _, _, _, _, _, _, _, _
  | .cup _, hg, _, _, _, _, _, _, _, _ | .cap _, hg, _, _, _, _, _, _, _, _ => by simp [isLegChain] at hg

theorem TgtIn.vb_le {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) : vb + nVars d ≤ nVars c := by
  induction h with
  | refl => simp
  | compR _ ih => simp only [nVars, CExpr.varKinds, List.length_append] at ih ⊢; omega
  | tens_l _ ih => simp only [nVars, CExpr.varKinds, List.length_append] at ih ⊢; omega
  | tens_r _ ih => simp only [nVars, CExpr.varKinds, List.length_append] at ih ⊢; omega

theorem isRU_nVars {R : CExpr R₀.signature} {u : WrapUnit R₀.signature} (h : IsRU fc R u) : 1 ≤ nVars R := by
  obtain ⟨f, k, g, rfl, -⟩ := h
  simp [nVars, CExpr.varKinds]
  omega

/-- **A listed readout and a decoder leaf have their readouts matched.** -/
theorem readMatch_leaf {f g : CExpr R₀.signature} {k : Fin R₀.signature.coupons} (hf : isLegChain f = true)
    (hg : isLegChain g = true) (hk : fc k = false) {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool} {pa l : ℕ}
    {p₁ p₀ : ℕ × Bool}
    (htg : (runTgt ws (.comp f (.comp (.occ k) g)) 0).length =
      (runTgt ws' (decoderLeafC kd pV pw pe pa l p₁ p₀) 0).length)
    (hvF : ((wrapUnits (.comp f (.comp (.occ k) g))).map WrapUnit.nVars).sum = nVars (.comp f (.comp (.occ k) g)))
    (hvE : ((decoderUnits (decoderLeafC (S := R₀.signature) kd pV pw pe pa l p₁ p₀)).map fun u => u.2 + 1).sum =
      nVars (decoderLeafC (S := R₀.signature) kd pV pw pe pa l p₁ p₀))
    (hn : (chainFlags g).length = ((R₀.signature.output kd).dropLast).length)
    (hLG : LG (decoderLeafC kd pV pw pe pa l p₁ p₀) (chainFlags g).length) :
    ReadMatch ws ws' outP fc LG (.comp f (.comp (.occ k) g)) (decoderLeafC kd pV pw pe pa l p₁ p₀) := by
  have hw : wrapUnits (CExpr.comp f (.comp (.occ k) g)) = [(k, chainFlags f, chainFlags g)] := by
    simp [wrapUnits, hf, hg]
  have hr : readoutUnits fc 0 (wrapUnits (CExpr.comp f (.comp (.occ k) g))) = [(0, (k, chainFlags f, chainFlags g))] := by
    rw [hw]; simp [readoutUnits, hk]
  refine ⟨htg, hvF, hvE, by rw [hr, decoderUnits_decoderLeafC]; rfl, ?_⟩
  intro ρ R oR iR vbR ρR pR u hT hR
  cases hT with
  | refl =>
      obtain ⟨f', k', g', e, -, -, -, rfl⟩ := hR
      simp only [CExpr.comp.injEq, CExpr.occ.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨0, by rw [hr]; rfl, kd, pV, pw, pe, pa, l, p₁, p₀, 0, 0, 0, .refl, .refl, ?_, rfl, ?_⟩
      · rw [decoderUnits_decoderLeafC, ← hn]; rfl
      · exact hLG
  | compR h =>
      cases h with
      | refl =>
          obtain ⟨f', k', g', e, -, -, -, -⟩ := hR
          simp only [CExpr.comp.injEq] at e
          obtain ⟨-, rfl⟩ := e
          simp [isLegChain] at hg
      | compR h =>
          obtain ⟨f', k', g', e, -⟩ := hR
          exact absurd e (tgtIn_legChain_not_comp hg h _ _)

end Lemmas

theorem PosAt.congr_vb {n : ℕ} {S : CouponSignature n} {c d : CExpr S} {o i vb vb' : ℕ} (h : PosAt c d o i vb)
    (e : vb = vb') : PosAt c d o i vb' := e ▸ h

theorem TgtAt.congr_p {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {c d : CExpr S} {o p p' : ℕ}
    (h : TgtAt ws c d o p) (e : p = p') : TgtAt ws c d o p' := e ▸ h

section Strip

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {ws ws' : WordProgram} {H : Type} [Group H]
  {outP : CExpr Q.R.signature → H} {fc : Fin Q.R.signature.coupons → Bool}
  {LG : CExpr Q.R.signature → ℕ → Prop}

/-- **A crossing node and an enlarged strip around trees with their readouts matched have their readouts
matched**, when the words of the crossing and of the strip have the same lengths. -/
theorem readMatch_strip (s : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (I : IslandPorts Q.R.signature)
    (Yw : Word) (kk : ℕ) (ec : CExpr Q.R.signature)
    (hY : (portWordAt ws Y).length = (portWordAt ws' (I.wp kk)).length)
    (hYd : (portWordAt ws Yd).length = (portWordAt ws' (I.wp (kk + 1))).length)
    (h : ReadMatch ws ws' outP fc LG cj ec) :
    ReadMatch ws ws' outP fc LG (Cat.crossNodeC ws₀ s Y Yd cj) (stripNodeC I Yw kk ec) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hw := wrapUnits_crossNodeC Cat ws₀ s Y Yd cj
  have hd := decoderUnits_stripNodeC I Yw kk ec
  refine ⟨?_, by rw [hw, h2, nVars_crossNodeC], by rw [hd, h3, nVars_stripNodeC], by rw [hw, hd, h4], ?_⟩
  · simp only [PlusCatalogue.crossNodeC, stripNodeC, runTgt, lettersAt, List.length_append, List.length_map,
      List.length_range]
    rw [length_runTgt_any cj _ 0, length_runTgt_any ec _ 0, h1, hY, hYd]
  intro ρ R oR iR vbR ρR pR u hT hR
  unfold PlusCatalogue.crossNodeC at hT
  cases hT with
  | refl => exact absurd hR not_isRU_comp_comp_tensor
  | compR hT =>
      cases hT with
      | refl => exact absurd hR not_isRU_comp_tensor
      | compR hT =>
          cases hT with
          | refl => exact absurd hR not_isRU_tensor
          | tens_l hT =>
              cases hT
              exact absurd hR (not_isRU_leaf fun _ _ => by simp)
          | tens_r hT =>
              cases hT with
              | refl => exact absurd hR not_isRU_tensor
              | tens_r hT =>
                  cases hT
                  exact absurd hR (not_isRU_leaf fun _ _ => by simp)
              | tens_l hT =>
                  obtain ⟨m, hm, kd, pV, pw, pe, pa, l, p₁, p₀, oD, iD, vbD, hP, hTa, hdu, hvb, hLG⟩ :=
                    h5 _ R _ _ _ ρR _ u hT hR
                  have hv0 : ∀ vb' : ℕ, nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
                      (nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
                        (nVars (CExpr.identity (S := Q.R.signature) Y) + vb')) = vb' := by
                    intro vb'
                    have := nVars_of_cexprNoVars _ (cexprNoVars_crossRight Cat ws₀ s false [Y])
                    simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢
                    simp [this]
                  have hP' := PosAt.trans (PosAt.tens_l (PosAt.tens_r (PosAt.compR (c := stripNodeC I Yw kk ec) .refl))) hP
                  have hTa' := TgtAt.trans (TgtAt.tens_l (TgtAt.tens_r (TgtAt.compR (c := stripNodeC I Yw kk ec) .refl)))
                    hTa
                  refine ⟨m, by rw [hw, hv0]; exact hm, kd, pV, pw, pe, pa, l, p₁, p₀, _, _, _, hP'.congr_vb (vb' := vbD) ?_,
                    hTa'.congr_p ?_, by rw [hd]; exact hdu, by rw [hd]; exact hvb, hLG⟩
                  · simp [nVars, CExpr.varKinds]
                  · simp [runTgt, lettersAt, hY]

end Strip

section Forest

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws ws' : WordProgram} {H : Type} [Group H]
  {outP : CExpr R₀.signature → H} {fc : Fin R₀.signature.coupons → Bool}
  {LG : CExpr R₀.signature → ℕ → Prop}

theorem nV_comp (f g : CExpr R₀.signature) : nVars (.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem nV_tensor (f g : CExpr R₀.signature) : nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem getElem?_map_shift (U : List (ℕ × WrapUnit R₀.signature)) (k m : ℕ) :
    (U.map fun p => (p.1 + k, p.2))[m]? = (U[m]?).map fun p => (p.1 + k, p.2) := by simp

theorem tl_comp (f g : CExpr R₀.signature) (o : ℕ) :
    (runTgt ws (.comp f g) o).length = (runTgt ws g 0).length := by
  simp only [runTgt]; exact length_runTgt_any g _ 0

theorem tl_tensor (f g : CExpr R₀.signature) (o : ℕ) :
    (runTgt ws (.tensor f g) o).length = (runTgt ws f 0).length + (runTgt ws g 0).length := by
  simp only [runTgt, List.length_append]; rw [length_runTgt_any f _ 0, length_runTgt_any g _ 0]

theorem ru_congr {k k' : ℕ} (U : List (WrapUnit R₀.signature)) (h : k = k') :
    readoutUnits fc k U = readoutUnits fc k' U := by subst h; rfl

theorem getElem?_append_right_eq {α : Type} (l₁ l₁' T : List α) (hl : l₁.length = l₁'.length) (m : ℕ)
    (hm : l₁.length ≤ m) : (l₁ ++ T)[m]? = (l₁' ++ T)[m]? := by
  rw [List.getElem?_append_right hm, List.getElem?_append_right (hl ▸ hm), hl]

/-- **The products of two pairs of trees with their readouts matched have their readouts matched**, the equality
tensor of three legs being a forced local tensor and the enlarged one a table. -/
theorem readMatch_prod (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hfd : fc ud.1 = true) (hnd : ud.nVars = nVars dupC) (l : ℕ) (s t : ℕ × Bool) {Fa Fb ea eb : CExpr R₀.signature}
    (hA : ReadMatch ws ws' outP fc LG Fa ea) (hB : ReadMatch ws ws' outP fc LG Fb eb) :
    ReadMatch ws ws' outP fc LG (.comp dupC (.tensor Fa Fb)) (.comp (.table l s t) (.tensor ea eb)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB
  have hw : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hd : decoderUnits (CExpr.comp (.table l s t) (.tensor ea eb)) = decoderUnits ea ++ decoderUnits eb := by
    simp [decoderUnits]
  have hu0 : readoutUnits fc 0 [ud] = [] := by simp [readoutUnits, hfd]
  have hr : readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor Fa Fb))) =
      (readoutUnits fc 0 (wrapUnits Fa)).map (fun p => (p.1 + nVars dupC, p.2)) ++
        (readoutUnits fc 0 (wrapUnits Fb)).map (fun p => (p.1 + (nVars dupC + nVars Fa), p.2)) := by
    rw [hw, readoutUnits_append, readoutUnits_append, hu0, List.nil_append,
      readoutUnits_shift0 (fc := fc), readoutUnits_shift0 (fc := fc) (_ + _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, hnd, a2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [runTgt, List.length_append]
    rw [length_runTgt_any Fa _ 0, length_runTgt_any Fb _ 0, length_runTgt_any ea _ 0, length_runTgt_any eb _ 0, a1, b1]
  · rw [hw]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnd, a2, b2,
      nV_comp, nV_tensor]
    omega
  · rw [hd]
    simp only [List.map_append, List.sum_append, a3, b3, nV_comp, nV_tensor]
    simp [nVars, CExpr.varKinds]
  · rw [hr, hd]
    simp only [List.length_append, List.length_map, a4, b4]
  intro ρ R oR iR vbR ρR pR u hT hR
  cases hT with
  | refl => exact absurd hR not_isRU_comp_tensor
  | compR hT =>
      cases hT with
      | refl => exact absurd hR not_isRU_tensor
      | tens_l hT =>
          obtain ⟨m, hm, kd, pV, pw, pe, pa, l', p₁, p₀, oD, iD, vbD, hP, hTa, hdu, hvb, hLG⟩ := a5 _ R _ _ _ ρR _ u hT hR
          have hml : m < (readoutUnits fc 0 (wrapUnits Fa)).length := (List.getElem?_eq_some_iff.mp hm).1
          have hdl : m < (decoderUnits ea).length := (List.getElem?_eq_some_iff.mp hdu).1
          refine ⟨m, ?_, kd, pV, pw, pe, pa, l', p₁, p₀, _, _, _,
            (PosAt.trans (PosAt.tens_l (PosAt.compR (c := CExpr.comp (.table l s t) (.tensor ea eb)) .refl)) hP).congr_vb
              (vb' := vbD) ?_,
            (TgtAt.trans (TgtAt.tens_l (TgtAt.compR (c := CExpr.comp (.table l s t) (.tensor ea eb)) .refl)) hTa).congr_p
              ?_, ?_, ?_, hLG⟩
          · rw [hr, List.getElem?_append_left (by simpa using hml), getElem?_map_shift, hm]
            simp [Nat.add_comm]
          · simp [nVars, CExpr.varKinds]
          · simp
          · rw [hd, List.getElem?_append_left hdl]; exact hdu
          · rw [hd, decOff_append_left _ _ (le_of_lt hdl)]; exact hvb
      | tens_r hT =>
          obtain ⟨m, hm, kd, pV, pw, pe, pa, l', p₁, p₀, oD, iD, vbD, hP, hTa, hdu, hvb, hLG⟩ := b5 _ R _ _ _ ρR _ u hT hR
          refine ⟨(readoutUnits fc 0 (wrapUnits Fa)).length + m, ?_, kd, pV, pw, pe, pa, l', p₁, p₀, _, _, _,
            (PosAt.trans (PosAt.tens_r (PosAt.compR (c := CExpr.comp (.table l s t) (.tensor ea eb)) .refl)) hP).congr_vb
              (vb' := decOff (decoderUnits (CExpr.comp (.table l s t) (.tensor ea eb)))
                ((readoutUnits fc 0 (wrapUnits Fa)).length + m)) ?_,
            (TgtAt.trans (TgtAt.tens_r (TgtAt.compR (c := CExpr.comp (.table l s t) (.tensor ea eb)) .refl)) hTa).congr_p
              ?_, ?_, rfl, hLG⟩
          · rw [hr, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, getElem?_map_shift,
              hm]
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
            omega
          · rw [hd, a4, decOff_append_right, a3, hvb]
            simp [nVars, CExpr.varKinds]
          · rw [length_runTgt_any ea _ 0, ← a1]
            simp
          · rw [hd, a4, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hdu

/-- **A product of three trees regrouped to the left keeps the readouts matched.** -/
theorem readMatch_reassoc (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hfd : fc ud.1 = true) (hnd : ud.nVars = nVars dupC) {FA FB FC e : CExpr R₀.signature}
    (hvA : ((wrapUnits FA).map WrapUnit.nVars).sum = nVars FA) (hvB : ((wrapUnits FB).map WrapUnit.nVars).sum = nVars FB)
    (h : ReadMatch ws ws' outP fc LG (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    ReadMatch ws ws' outP fc LG (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set nd := nVars dupC with hndd
  have hu0 : ∀ k, readoutUnits fc k [ud] = [] := fun k => by simp [readoutUnits, hfd]
  have hw1 : wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      [ud] ++ (wrapUnits FA ++ ([ud] ++ (wrapUnits FB ++ wrapUnits FC))) := by simp [wrapUnits, hdupU]
  have hw2 : wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      [ud] ++ (([ud] ++ (wrapUnits FA ++ wrapUnits FB)) ++ wrapUnits FC) := by simp [wrapUnits, hdupU]
  set T := readoutUnits fc (nd + nd + nVars FA) (wrapUnits FB) ++
    readoutUnits fc (nd + nd + nVars FA + nVars FB) (wrapUnits FC) with hT
  have hr1 : readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC))))) =
      readoutUnits fc nd (wrapUnits FA) ++ T := by
    rw [hw1]
    simp only [readoutUnits_append, hu0, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.sum_append, hnd, hvA, hvB]
    exact congrArg₂ (· ++ ·) (ru_congr _ (by omega)) (congrArg₂ (· ++ ·) (ru_congr _ (by omega)) (ru_congr _ (by omega)))
  have hr2 : readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC))) =
      readoutUnits fc (nd + nd) (wrapUnits FA) ++ T := by
    rw [hw2]
    simp only [readoutUnits_append, hu0, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.map_append, List.sum_append, hnd, hvA, hvB, List.append_assoc]
    exact congrArg₂ (· ++ ·) (ru_congr _ (by omega)) (congrArg₂ (· ++ ·) (ru_congr _ (by omega)) (ru_congr _ (by omega)))
  have hlenA : ∀ k, (readoutUnits fc k (wrapUnits FA)).length = (readoutUnits fc 0 (wrapUnits FA)).length := fun k => by
    rw [readoutUnits_shift0 (fc := fc) k, List.length_map]
  have hTlo : ∀ q ∈ T, nd + nd + nVars FA ≤ q.1 := by
    intro q hq
    rw [hT, List.mem_append] at hq
    rcases hq with hq | hq
    · exact (readoutUnits_bound _ _ q hq).1
    · have := (readoutUnits_bound _ _ q hq).1; omega
  have hAhi : ∀ k, ∀ q ∈ readoutUnits fc k (wrapUnits FA), q.1 < k + nVars FA := by
    intro k q hq
    have := readoutUnits_bound k _ q hq
    have := wrapUnit_nVars_pos q.2
    omega
  have htail : ∀ (m k : ℕ) (q : ℕ × WrapUnit R₀.signature), (readoutUnits fc k (wrapUnits FA) ++ T)[m]? = some q →
      k + nVars FA ≤ q.1 → (readoutUnits fc 0 (wrapUnits FA)).length ≤ m := by
    intro m k q hq hk
    by_contra hlt
    rw [List.getElem?_append_left (by rw [hlenA]; omega)] at hq
    have := hAhi k q (List.mem_of_getElem? hq)
    omega
  have hswap : ∀ (m k k' : ℕ), (readoutUnits fc 0 (wrapUnits FA)).length ≤ m →
      (readoutUnits fc k (wrapUnits FA) ++ T)[m]? = (readoutUnits fc k' (wrapUnits FA) ++ T)[m]? := fun m k k' hm =>
    getElem?_append_right_eq _ _ T ((hlenA k).trans (hlenA k').symm) m (by rw [hlenA]; exact hm)
  refine ⟨?_, ?_, h3, by rw [hr2, ← h4, hr1]; simp [hlenA], ?_⟩
  · rw [← h1]
    simp only [tl_comp, tl_tensor]
    omega
  · have h2' := h2
    rw [hw1] at h2'
    rw [hw2]
    simp only [List.map_append, List.sum_append, nV_comp, nV_tensor] at h2' ⊢
    omega
  intro ρ R oR iR vbR ρR pR u hTg hR
  cases hTg with
  | refl => exact absurd hR not_isRU_comp_tensor
  | compR hTg =>
      cases hTg with
      | refl => exact absurd hR not_isRU_tensor
      | tens_r hTg =>
          -- the third tree
          obtain ⟨m, hm, hD⟩ := h5 ρ R _ _ _ ρR _ u (.compR (.tens_r (.compR (.tens_r hTg)))) hR
          rw [hr1] at hm
          have hmA := htail m nd _ hm (by simp only; omega)
          refine ⟨m, ?_, ?_⟩
          · rw [hr2, hswap m _ nd hmA, hm]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, nV_comp, nV_tensor]
            omega
          · rw [show ∀ a, (runTgt ws (CExpr.comp dupC (.tensor FA FB)) 0).length + a =
                (runTgt ws FA 0).length + ((runTgt ws FB 0).length + a) from fun a => by
                  simp only [tl_comp, tl_tensor]; omega]
            exact hD
      | tens_l hTg =>
          cases hTg with
          | refl => exact absurd hR not_isRU_comp_tensor
          | compR hTg =>
              cases hTg with
              | refl => exact absurd hR not_isRU_tensor
              | tens_r hTg =>
                  -- the second tree
                  obtain ⟨m, hm, hD⟩ := h5 ρ R _ _ _ ρR _ u (.compR (.tens_r (.compR (.tens_l hTg)))) hR
                  rw [hr1] at hm
                  have hmA := htail m nd _ hm (by simp only; omega)
                  refine ⟨m, ?_, ?_⟩
                  · rw [hr2, hswap m _ nd hmA, hm]
                    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
                    omega
                  · convert hD using 2
              | tens_l hTg =>
                  -- the first tree
                  have hlift : permLift (outP (CExpr.comp dupC (.tensor FB FC)))
                      (outP (CExpr.comp dupC (.tensor FB FC)) * permLift (outP FB) (permLift (outP FC) ρ)) =
                      permLift (outP FB) (permLift (outP FC) ρ) := by
                    simp [permLift]
                  have hTg' := hTg
                  rw [← hlift] at hTg'
                  obtain ⟨m, hm, hD⟩ := h5 _ R _ _ _ ρR _ u (.compR (.tens_l hTg')) hR
                  rw [hr1] at hm
                  have hvb := hTg.vb_le
                  have hR1 := isRU_nVars hR
                  have hmA : m < (readoutUnits fc 0 (wrapUnits FA)).length := by
                    by_contra hge
                    rw [List.getElem?_append_right (by rw [hlenA]; omega)] at hm
                    have := hTlo _ (List.mem_of_getElem? hm)
                    simp only at this
                    omega
                  refine ⟨m, ?_, hD⟩
                  rw [List.getElem?_append_left (by rw [hlenA]; exact hmA), readoutUnits_shift0 (fc := fc) nd,
                    getElem?_map_shift] at hm
                  rw [hr2, List.getElem?_append_left (by rw [hlenA]; exact hmA), readoutUnits_shift0 (fc := fc) (nd + nd),
                    getElem?_map_shift]
                  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hm
                  rw [hq]
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hqe ⊢
                  exact ⟨by omega, hqe.2⟩

theorem uv_dup (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hnd : ud.nVars = nVars dupC) {A B : CExpr R₀.signature}
    (hA : ((wrapUnits A).map WrapUnit.nVars).sum = nVars A) (hB : ((wrapUnits B).map WrapUnit.nVars).sum = nVars B) :
    ((wrapUnits (.comp dupC (.tensor A B))).map WrapUnit.nVars).sum = nVars (.comp dupC (.tensor A B)) := by
  simp only [wrapUnits, hdupU, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, hnd, hA, hB, nV_comp, nV_tensor]
  omega

theorem uv_pubForest (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hnd : ud.nVars = nVars dupC) :
    ∀ (Ls : List (CExpr R₀.signature)) (F : CExpr R₀.signature), ((wrapUnits F).map WrapUnit.nVars).sum = nVars F →
      (∀ G ∈ Ls, ((wrapUnits G).map WrapUnit.nVars).sum = nVars G) →
      ((wrapUnits (pubForest dupC F Ls)).map WrapUnit.nVars).sum = nVars (pubForest dupC F Ls)
  | [], F, hF, _ => hF
  | G :: rest, F, hF, hL =>
      uv_dup dupC ud hdupU hnd (uv_pubForest dupC ud hdupU hnd rest G (hL G List.mem_cons_self)
        fun G' h => hL G' (List.mem_cons_of_mem _ h)) hF

/-- **Accumulated forests keep the readouts matched.** -/
theorem readMatch_pubAcc (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hfd : fc ud.1 = true) (hnd : ud.nVars = nVars dupC) (l : ℕ) (s t : ℕ × Bool) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature)) (Facc eacc : CExpr R₀.signature),
      (∀ p ∈ Ls, ReadMatch ws ws' outP fc LG p.1 p.2) → ReadMatch ws ws' outP fc LG Facc eacc →
      ReadMatch ws ws' outP fc LG (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc (.table l s t) eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, ReadMatch ws ws' outP fc LG p.1 p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := readMatch_pubAcc dupC ud hdupU hfd hnd l s t rest (.comp dupC (.tensor Ft Facc))
        (.comp (.table l s t) (.tensor et eacc)) hL' (readMatch_prod dupC ud hdupU hfd hnd l s t hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr := uv_pubForest dupC ud hdupU hnd (rest'.map Prod.fst) q.1 (hL' q List.mem_cons_self).2.1
            fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact (hL' p (List.mem_cons_of_mem _ hp)).2.1
          show ReadMatch ws ws' outP fc LG
            (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact readMatch_reassoc dupC ud hdupU hfd hnd hVr hTt.2.1 ih

/-- **Forests of trees with their readouts matched have their readouts matched.** -/
theorem readMatch_forest (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature) (hdupU : wrapUnits dupC = [ud])
    (hfd : fc ud.1 = true) (hnd : ud.nVars = nVars dupC) (l : ℕ) (s t : ℕ × Bool)
    (F₁ e₁ : CExpr R₀.signature) (Ls : List (CExpr R₀.signature × CExpr R₀.signature))
    (h₁ : ReadMatch ws ws' outP fc LG F₁ e₁) (hL : ∀ p ∈ Ls, ReadMatch ws ws' outP fc LG p.1 p.2) :
    ReadMatch ws ws' outP fc LG (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc (.table l s t) e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact readMatch_pubAcc dupC ud hdupU hfd hnd l s t Ls F₁ e₁ hL h₁

end Forest

end SymPlGH.Paper.Section14Record
