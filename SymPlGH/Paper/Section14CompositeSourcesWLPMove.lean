module

public import SymPlGH.Paper.Section14CompositeSourcesWLP

/-!
# The sources of the move for the term at an unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The emitted vector of the kit (`leafRun`) grows the stored form of the bigon (`pGrow_leafRun`); with it the content of
the face beyond (`wlpContent`) and the move for the term (`wlpStep`) check the sources of their critical nodes when the
stored forms of the bigon and of the face beyond have their sources (`wlpStep_crit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

/-- **The emitted vector grows the stored form of the bigon.** -/
theorem pGrow_leafRun (cT : ℕ → ℕ) (r : Record) (d : ℕ) : PGrow K (r, r.bigonForm d) (r.leafRun ops cT d) := by
  unfold Record.leafRun Record.leafAligned
  exact ((pGrow_wlpRotStep ops hrot r _ _).trans (pGrow_emitStep ops cT _ _ _)).trans
    (pGrow_wlpRotStep ops hrot _ _ _)

/-- **The content of the face beyond checks the sources of its critical nodes.** -/
theorem wlpContent_crit (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem) :
    r.Extends (wlpContent ops (leafEmission ops cT dT) r d U new).1 ∧
      ∀ Rf, (wlpContent ops (leafEmission ops cT dT) r d U new).1.Extends Rf →
        (∀ i, i < (wlpContent ops (leafEmission ops cT dT) r d U new).1.exprs.length → RotAt Rf i) →
        FormW K Rf (r.bigonForm d) → FormW K Rf (r.wlpFρ d) →
        CritOK K Rf r (wlpContent ops (leafEmission ops cT dT) r d U new).1 := by
  set lk := leafEmission ops cT dT
  set s₀ := r.wlpS₀ lk d
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : s₀.program = (r.leafRun ops cT d).1.program := hp
  have he' : s₀.exprs = (r.leafRun ops cT d).1.exprs := he
  have hL := pGrow_leafRun ops hrot cT r d
  have h₀ : r.Extends s₀ := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hs₀L : s₀.Extends (r.leafRun ops cT d).1 := ⟨⟨[], by simp [hp']⟩, ⟨[], by simp [he']⟩⟩
  have hLs₀ : (r.leafRun ops cT d).1.Extends s₀ := ⟨⟨[], by simp [hp']⟩, ⟨[], by simp [he']⟩⟩
  have hfE : (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩ = (r.leafRun ops cT d).2 := rfl
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have g₁ := pGrow_wlpRotStep ops hrot s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  obtain ⟨hJe, hJ⟩ := wlpJuxtStep_srcGrow ops x₁.1 (r.leafRun ops cT d).2 x₁.2
  set x₂ := wlpJuxtStep ops x₁.1 (r.leafRun ops cT d).2 x₁.2
  set xF := wlpRotStep ops (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).1
      (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have g₃ : PGrow K (x₂.1, x₂.2) xF := (pGrow_wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).trans
    (pGrow_wlpRotStep ops hrot _ _ ((new ++ r.wlpSuf d U).map r.wlpItemPair))
  have hdef : wlpContent ops lk r d U new = xF := rfl
  rw [hdef]
  have e₁ : r.Extends x₁.1 := extends_trans h₀ g₁.ext
  refine ⟨extends_trans (extends_trans e₁ hJe) g₃.ext, fun Rf hR hrot' hFb hFρ => ?_⟩
  have l₃ : x₂.1.exprs.length ≤ xF.1.exprs.length := g₃.ext.length_le
  have lJ : x₁.1.exprs.length ≤ x₂.1.exprs.length := hJe.length_le
  have l₁ : s₀.exprs.length ≤ x₁.1.exprs.length := g₁.ext.length_le
  have hR₂ : x₂.1.Extends Rf := extends_trans g₃.ext hR
  have hR₁ : x₁.1.Extends Rf := extends_trans hJe hR₂
  have hR₀ : s₀.Extends Rf := extends_trans g₁.ext hR₁
  have hl₀ : s₀.exprs.length ≤ x₁.1.exprs.length := l₁
  obtain ⟨hFL, hc_l⟩ := hL.step Rf (extends_trans hLs₀ hR₀)
    (fun i hi => hrot' i (by rw [← he'] at hi; omega)) hFb
  have lx₁ : x₁.1.exprs.length ≤ xF.1.exprs.length := le_trans lJ l₃
  obtain ⟨hF₁, hc₁⟩ := g₁.step Rf hR₁ (fun i hi => hrot' i (lt_of_lt_of_le hi lx₁)) hFρ
  obtain ⟨hF₂, hc₂⟩ := hJ Rf hR₂ hFL hF₁
  obtain ⟨-, hc₃⟩ := g₃.step Rf hR (fun i hi => hrot' i hi) hF₂
  have hcL' : CritOK K Rf r s₀ := fun j h1 h2 e hej hce => hc_l j h1 (by rw [← he']; exact h2) e hej hce
  exact critOK_trans (s' := x₂.1) l₃ (critOK_trans (s' := x₁.1) lJ (critOK_trans (s' := s₀) l₁ hcL' hc₁) hc₂) hc₃

/-- **The move for the term at an unshaded doubled leaf checks the sources of its critical nodes**, when the stored
forms of the bigon and of the face beyond have their sources. -/
theorem wlpStep_crit (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : wlpStep ops (leafEmission ops cT dT) r d = some r') :
    r.Extends r' ∧ ∀ Rf, r'.Extends Rf → (∀ i, i < r'.exprs.length → RotAt Rf i) →
      FormW K Rf (r.bigonForm d) → FormW K Rf (r.wlpFρ d) → CritOK K Rf r r' := by
  unfold wlpStep at h
  split at h
  · cases h
  next U cz th _ =>
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hx, hc⟩ := wlpContent_crit ops hrot cT dT r d U
    ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
      readoutItems (((leafEmission ops cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2)))
  refine ⟨⟨⟨_, hx.1.choose_spec⟩, ⟨_, hx.2.choose_spec⟩⟩, fun Rf hR hrA hFb hFρ => ?_⟩
  exact hc Rf ⟨hR.1, hR.2⟩ hrA hFb hFρ

end SymPlGH.Paper.Section14Composite
