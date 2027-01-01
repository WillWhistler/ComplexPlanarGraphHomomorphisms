module

public import SymPlGH.Even.Direct.White.WhitePetalFuseNorm

/-!
# The normalization of factors reads its vacua only through their currents (proof of Lemma 14.23)

Two lists of factors with the same shores whose vacua have the same currents (`FactorsAlike`) have normal forms
whose factors have the same currents, and the same scale of the normalization (`vnorm_alike`). So the constant of
a gather map depends on the four vacua only through their currents (`vnormScale_alike`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

section Alike

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) (F : FuseAddrs)
  (ws : WordProgram)

/-- Two factors with the same shore whose vacua have the same currents. -/
def FactorAlike (p p' : Option ℕ × Bool) : Prop := p.2 = p'.2 ∧ p.1.map X.vacLetter = p'.1.map X.vacLetter

/-- Two lists of factors, alike entry by entry. -/
def FactorsAlike (fs fs' : List (Option ℕ × Bool)) : Prop := List.Forall₂ (FactorAlike X) fs fs'

variable {X}

theorem vjoin_alike {ω ω' : ℕ} (h : X.vacLetter ω = X.vacLetter ω') {o o' : Option ℕ}
    (ho : o.map X.vacLetter = o'.map X.vacLetter) :
    (X.vjoinF ω o).map X.vacLetter = (X.vjoinF ω' o').map X.vacLetter ∧ X.vjoinScale ω o = X.vjoinScale ω' o' := by
  cases o with
  | none =>
      cases o' with
      | none => simp [ReplayTable.FoldedExtraction.vjoinF, ReplayTable.FoldedExtraction.vjoinScale, h]
      | some _ => cases ho
  | some ω₂ =>
      cases o' with
      | none => cases ho
      | some ω₂' =>
          simp only [Option.map_some, Option.some.injEq] at ho
          simp [ReplayTable.FoldedExtraction.vjoinF, ReplayTable.FoldedExtraction.vjoinScale, h, ho]

theorem cross_alike (Xw : Word) {o o' : Option ℕ} (ho : o.map X.vacLetter = o'.map X.vacLetter) :
    (X.crossF Xw o).map X.vacLetter = (X.crossF Xw o').map X.vacLetter ∧ X.tauScale Xw o = X.tauScale Xw o' := by
  cases o with
  | none =>
      cases o' with
      | none => exact ⟨rfl, rfl⟩
      | some _ => cases ho
  | some ω₂ =>
      cases o' with
      | none => cases ho
      | some ω₂' =>
          simp only [Option.map_some, Option.some.injEq] at ho
          refine ⟨?_, ?_⟩
          · by_cases hX : Xw = []
            · simp [ReplayTable.FoldedExtraction.crossF, hX, ho]
            · simp [ReplayTable.FoldedExtraction.crossF, hX, ho]
          · simp [ReplayTable.FoldedExtraction.tauScale, ho]

theorem vprepend_alike {p p' : Option ℕ × Bool} (hp : FactorAlike X p p') {fb fa fb' fa' : Option ℕ}
    (hb : fb.map X.vacLetter = fb'.map X.vacLetter) (ha : fa.map X.vacLetter = fa'.map X.vacLetter) :
    (X.vprependF F ws p.1 p.2 fb fa).1.map X.vacLetter = (X.vprependF F ws p'.1 p'.2 fb' fa').1.map X.vacLetter ∧
    (X.vprependF F ws p.1 p.2 fb fa).2.map X.vacLetter = (X.vprependF F ws p'.1 p'.2 fb' fa').2.map X.vacLetter ∧
    X.vprependScale F ws p.1 p.2 fb fa = X.vprependScale F ws p'.1 p'.2 fb' fa' := by
  obtain ⟨o, s⟩ := p
  obtain ⟨o', s'⟩ := p'
  obtain ⟨hs, ho⟩ := hp
  simp only at hs ho
  subst hs
  cases o with
  | none =>
      cases o' with
      | none => exact ⟨hb, ha, rfl⟩
      | some _ => cases ho
  | some ω =>
      cases o' with
      | none => cases ho
      | some ω' =>
          simp only [Option.map_some, Option.some.injEq] at ho
          cases s
          · have hc := cross_alike (ws.word (F.letter (X.vacLetter ω) true)) hb
            have hj := vjoin_alike ho ha
            simp only [ReplayTable.FoldedExtraction.vprependF, ReplayTable.FoldedExtraction.vprependScale,
              Bool.false_eq_true, ite_false, ← ho]
            exact ⟨hc.1, hj.1, by rw [hc.2, hj.2]⟩
          · have hj := vjoin_alike ho hb
            simp only [ReplayTable.FoldedExtraction.vprependF, ReplayTable.FoldedExtraction.vprependScale, ite_true]
            exact ⟨hj.1, ha, hj.2⟩

/-- **Alike lists of factors have alike normal forms and the same scale.** -/
theorem vnorm_alike : ∀ {fs fs' : List (Option ℕ × Bool)}, FactorsAlike X fs fs' →
    (X.vnormF F ws fs).1.map X.vacLetter = (X.vnormF F ws fs').1.map X.vacLetter ∧
    (X.vnormF F ws fs).2.map X.vacLetter = (X.vnormF F ws fs').2.map X.vacLetter ∧
    X.vnormScale F ws fs = X.vnormScale F ws fs'
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | p :: fs, p' :: fs', List.Forall₂.cons hp h => by
      obtain ⟨h1, h2, h3⟩ := vnorm_alike h
      obtain ⟨k1, k2, k3⟩ := vprepend_alike F ws hp h1 h2
      simp only [ReplayTable.FoldedExtraction.vnormF, ReplayTable.FoldedExtraction.vnormScale]
      exact ⟨k1, k2, by rw [k3, h3]⟩

/-- **The scale of a normalization depends on the vacua only through their currents.** -/
theorem vnormScale_alike {fs fs' : List (Option ℕ × Bool)} (h : FactorsAlike X fs fs') :
    X.vnormScale F ws fs = X.vnormScale F ws fs' :=
  (vnorm_alike F ws h).2.2

end Alike

end SymPlGH.Paper.Section14Record
