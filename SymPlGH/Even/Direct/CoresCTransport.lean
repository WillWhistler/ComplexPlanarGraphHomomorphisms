module

public import SymPlGH.Even.Direct.Route.RouteIslandCoreWords

/-!
# The island cores of an expression with its ports moved or its coupons mapped

Lemma 14.22 (the island cores, which retain every coordinate in both
physical rails), at the expression of an entry with its ports moved to the ports of its program.

An enlarged root with independent leg addresses reading its decoder legs on summed letters keeps both with its ports
moved to ports of a second program carrying their words (`enlargedLegs_mapAddr`), and with its coupons mapped into a
datum keeping the words of the coupons (`enlargedLegs_mapSig`); so do the island cores (`coreLegs_mapAddr`,
`coreLegs_mapSig`) and every expression with its island cores of that form (`CExpr.CoresC.mapAddr`,
`CExpr.CoresC.mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section MapAddr

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}
  {closeL localL stripL leafL : ℕ → Bool} {sm : Fin n → Bool} {lo : Letter → Fin n}

/-- **An enlarged root with independent leg addresses keeps its form and its summed decoder legs with its ports
moved** to ports of a second program carrying their words, the moves keeping the orientations. -/
theorem enlargedLegs_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) {U : CExpr S}
    (hU : EnlargedCK localL stripL leafL U) :
    EnlargedLegsC sm lo ws U → U.PortsMoved ws ws' f →
      EnlargedCK localL stripL leafL (U.mapAddr f) ∧ EnlargedLegsC sm lo ws' (U.mapAddr f) := by
  induction hU with
  | node hl _ ih =>
      intro hL hm
      obtain ⟨h1, h2⟩ := ih hL hm.2
      exact ⟨.node hl h1, h2⟩
  | tensor _ _ ihf ihg =>
      intro hL hm
      obtain ⟨f1, f2⟩ := ihf hL.1 hm.1
      obtain ⟨g1, g2⟩ := ihg hL.2 hm.2
      exact ⟨.tensor f1 g1, f2, g2⟩
  | strip hl _ ih =>
      intro hL hm
      obtain ⟨c1, c2⟩ := ih hL.2.1 hm.2.2.1
      exact ⟨.strip hl c1, trivial, c2, trivial⟩
  | leaf hl => exact fun _ _ => ⟨.leaf hl, trivial⟩
  | @decLeaf k r l w₀ w₁ ds ds' i e s t hl =>
      intro hL hm
      have hr : portWordAt ws' (f (r, false)) = portWordAt ws (r, false) := hm.1.2.1.1.1.2.2.2
      have e₁ : f (r, false) = ((f (r, false)).1, false) := Prod.ext rfl (hf _)
      simp only [CExpr.mapAddr]
      rw [decoderExpr_mapAddr hf k r]
      refine ⟨.decLeaf hl, fun a ha => ?_⟩
      have ha' : a ∈ portWordAt ws' (f (r, false)) := by
        rw [e₁]
        exact ha
      rw [hr] at ha'
      exact hL a ha'

/-- **An island core with independent leg addresses keeps its form and its summed decoder legs with its ports
moved.** -/
theorem coreLegs_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) {J : CExpr S}
    (hJ : IslandCoreCK closeL localL stripL leafL J) (hL : EnlargedLegsC sm lo ws J) (hm : J.PortsMoved ws ws' f) :
    IslandCoreCK closeL localL stripL leafL (J.mapAddr f) ∧ EnlargedLegsC sm lo ws' (J.mapAddr f) :=
  match J, hJ, hL, hm with
  | .comp (.table _ _ _) _, ⟨hcl, hU⟩, hL, hm =>
      have h := enlargedLegs_mapAddr hf hU hL hm.2
      ⟨⟨hcl, h.1⟩, h.2⟩

/-- **An expression with its island cores of the enlarged form with summed decoder legs keeps them with its ports
moved** to ports of a second program carrying their words (Lemma 14.22). -/
theorem CExpr.CoresC.mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) :
    ∀ {c : CExpr S}, CExpr.CoresC closeL localL stripL leafL sm lo ws c → c.PortsMoved ws ws' f →
      CExpr.CoresC closeL localL stripL leafL sm lo ws' (c.mapAddr f)
  | .comp g h, hc, hm => by
      have he : isIslandC closeL (.comp (g.mapAddr f) (h.mapAddr f)) = isIslandC closeL (.comp g h) :=
        isIslandC_mapAddr f (.comp g h)
      show CExpr.CoresC closeL localL stripL leafL sm lo ws' (.comp (g.mapAddr f) (h.mapAddr f))
      unfold CExpr.CoresC
      by_cases hi : isIslandC closeL (.comp g h) = true
      · rw [ite_eq_left (he.trans hi)]
        have hk := hc.core hi
        exact coreLegs_mapAddr hf hk.1 hk.2 hm
      · have hi' : isIslandC closeL (.comp g h) = false := by simpa using hi
        rw [ite_eq_right (by rw [he]; exact hi)]
        obtain ⟨h1, h2⟩ := hc.comp hi'
        exact ⟨CExpr.CoresC.mapAddr hf h1 hm.1, CExpr.CoresC.mapAddr hf h2 hm.2⟩
  | .tensor _ _, hc, hm => ⟨CExpr.CoresC.mapAddr hf hc.1 hm.1, CExpr.CoresC.mapAddr hf hc.2 hm.2⟩
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .table _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .select _, _, _ => trivial

end MapAddr

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} (emb : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (emb k) = S.input k) (hout : ∀ k, S'.output (emb k) = S.output k)
  {ws : WordProgram} {closeL localL stripL leafL : ℕ → Bool} {sm : Fin n → Bool} {lo : Letter → Fin n}

include hin hout in
/-- **An enlarged root with independent leg addresses keeps its form and its summed decoder legs with its coupons
mapped** into a datum keeping the words of the coupons. -/
theorem enlargedLegs_mapSig {U : CExpr S} (hU : EnlargedCK localL stripL leafL U) :
    EnlargedLegsC sm lo ws U →
      EnlargedCK localL stripL leafL (CExpr.mapSig emb U) ∧ EnlargedLegsC sm lo ws (CExpr.mapSig emb U) := by
  induction hU with
  | node hl _ ih =>
      intro hL
      obtain ⟨h1, h2⟩ := ih hL
      exact ⟨.node hl h1, h2⟩
  | tensor _ _ ihf ihg =>
      intro hL
      obtain ⟨f1, f2⟩ := ihf hL.1
      obtain ⟨g1, g2⟩ := ihg hL.2
      exact ⟨.tensor f1 g1, f2, g2⟩
  | strip hl _ ih =>
      intro hL
      obtain ⟨c1, c2⟩ := ih hL.2.1
      exact ⟨.strip hl c1, trivial, c2, trivial⟩
  | leaf hl => exact fun _ => ⟨.leaf hl, trivial⟩
  | @decLeaf k r l w₀ w₁ ds ds' i e s t hl =>
      intro hL
      simp only [CExpr.mapSig]
      rw [decoderExpr_mapSig emb hin hout k r]
      exact ⟨.decLeaf hl, hL⟩

include hin hout in
/-- **An island core with independent leg addresses keeps its form and its summed decoder legs with its coupons
mapped.** -/
theorem coreLegs_mapSig {J : CExpr S} (hJ : IslandCoreCK closeL localL stripL leafL J)
    (hL : EnlargedLegsC sm lo ws J) :
    IslandCoreCK closeL localL stripL leafL (CExpr.mapSig emb J) ∧ EnlargedLegsC sm lo ws (CExpr.mapSig emb J) :=
  match J, hJ, hL with
  | .comp (.table _ _ _) _, ⟨hcl, hU⟩, hL =>
      have h := enlargedLegs_mapSig emb hin hout hU hL
      ⟨⟨hcl, h.1⟩, h.2⟩

include hin hout in
/-- **An expression with its island cores of the enlarged form with summed decoder legs keeps them with its coupons
mapped** into a datum keeping the words of the coupons (Lemma 14.22). -/
theorem CExpr.CoresC.mapSig :
    ∀ {c : CExpr S}, CExpr.CoresC closeL localL stripL leafL sm lo ws c →
      CExpr.CoresC closeL localL stripL leafL sm lo ws (CExpr.mapSig emb c)
  | .comp g h, hc => by
      have he : isIslandC closeL (.comp (CExpr.mapSig emb g) (CExpr.mapSig emb h)) = isIslandC closeL (.comp g h) :=
        isIslandC_mapSig emb (.comp g h)
      show CExpr.CoresC closeL localL stripL leafL sm lo ws (.comp (CExpr.mapSig emb g) (CExpr.mapSig emb h))
      unfold CExpr.CoresC
      by_cases hi : isIslandC closeL (.comp g h) = true
      · rw [ite_eq_left (he.trans hi)]
        have hk := hc.core hi
        exact coreLegs_mapSig emb hin hout hk.1 hk.2
      · have hi' : isIslandC closeL (.comp g h) = false := by simpa using hi
        rw [ite_eq_right (by rw [he]; exact hi)]
        obtain ⟨h1, h2⟩ := hc.comp hi'
        exact ⟨CExpr.CoresC.mapSig h1, CExpr.CoresC.mapSig h2⟩
  | .tensor _ _, hc => ⟨CExpr.CoresC.mapSig hc.1, CExpr.CoresC.mapSig hc.2⟩
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end MapSig

end SymPlGH.Record.Direct
