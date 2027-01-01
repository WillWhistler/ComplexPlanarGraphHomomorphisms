module

public import SymPlGH.Paper.Section14CompositeBodiesWLP
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvExprs

/-!
# The constructions (C1) of the move for the term at an unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The emitted vector of the kit (`leafRun`) grows the stored form of the bigon (`pBGrow_leafRun`); with it the content of
the face beyond (`wlpContent`) grows the record, and the move for the term (`wlpStep`), which stores the form of the new
content, grows the record when the forms of the bigon and of the face beyond are stored forms (`bGrow_wlpStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)
  (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (hw : ∀ w, (Cat.wl (K.wire w)).length ≤ c)
include hD hB hL hw

/-- **The emitted vector grows the stored form of the bigon.** -/
theorem pBGrow_leafRun (cT : ℕ → ℕ) (r : Record) (d : ℕ) :
    PBGrow Cat leg K Dc Bc Lc c (r, r.bigonForm d) (r.leafRun ops cT d) := by
  unfold Record.leafRun Record.leafAligned
  exact ((pBGrow_wlpRotStep ops r _ _).trans (pBGrow_emitStep ops hD hB hL hw cT _ _ _)).trans
    (pBGrow_wlpRotStep ops _ _ _)

/-- **The content of the face beyond grows the record**, its form of the shape when the forms of the bigon and of the
face beyond are. -/
theorem wlpContent_bodies (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem) :
    r.Extends (wlpContent ops (leafEmission ops cT dT) r d U new).1 ∧
      (Record.FormShape Cat c r → Record.FormShape Cat c (wlpContent ops (leafEmission ops cT dT) r d U new).1) ∧
      (Record.MapShape Cat c r (r.bigonForm d).map → Record.MapShape Cat c r (r.wlpFρ d).map →
        Record.MapShape Cat c (wlpContent ops (leafEmission ops cT dT) r d U new).1
          (wlpContent ops (leafEmission ops cT dT) r d U new).2.map) ∧
      ∀ Rf, (wlpContent ops (leafEmission ops cT dT) r d U new).1.Extends Rf → Record.FormShape Cat c r →
        Record.MapShape Cat c r (r.bigonForm d).map → Record.MapShape Cat c r (r.wlpFρ d).map →
        BCritOK Cat leg K Dc Bc Lc Rf r (wlpContent ops (leafEmission ops cT dT) r d U new).1 := by
  set lk := leafEmission ops cT dT
  set s₀ := r.wlpS₀ lk d
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : s₀.program = (r.leafRun ops cT d).1.program := hp
  have he' : s₀.exprs = (r.leafRun ops cT d).1.exprs := he
  have hLr := pBGrow_leafRun (Cat := Cat) (leg := leg) ops hD hB hL hw cT r d
  have h₀ : r.Extends s₀ := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hfo₀ : s₀.forms = r.forms := rfl
  have hLs₀ : (r.leafRun ops cT d).1.Extends s₀ := ⟨⟨[], by simp [hp']⟩, ⟨[], by simp [he']⟩⟩
  have hs₀L : s₀.Extends (r.leafRun ops cT d).1 := ⟨⟨[], by simp [hp']⟩, ⟨[], by simp [he']⟩⟩
  have hfE : (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩ = (r.leafRun ops cT d).2 := rfl
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have g₁ := pBGrow_wlpRotStep (Cat := Cat) (leg := leg) (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) ops s₀ (r.wlpFρ d)
    ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 (r.leafRun ops cT d).2 x₁.2
  set xF := wlpRotStep ops (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).1
      (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have g₃ : PBGrow Cat leg K Dc Bc Lc c (x₂.1, x₂.2) xF :=
    (pBGrow_wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).trans
      (pBGrow_wlpRotStep ops _ _ ((new ++ r.wlpSuf d U).map r.wlpItemPair))
  have hdef : wlpContent ops lk r d U new = xF := rfl
  rw [hdef]
  have hF₀ : Record.FormShape Cat c r → Record.FormShape Cat c s₀ :=
    formShape_of_forms h₀ fun g hg => Or.inl (by rw [hfo₀] at hg; exact hg)
  have hmE : Record.MapShape Cat c r (r.bigonForm d).map →
      Record.MapShape Cat c x₁.1 (r.leafRun ops cT d).2.map := fun hb =>
    ((hLr.map hb).extend hLs₀).extend g₁.ext
  have hmρ : Record.MapShape Cat c r (r.wlpFρ d).map → Record.MapShape Cat c x₁.1 x₁.2.map := fun hρ =>
    g₁.map (hρ.extend h₀)
  obtain ⟨hJe, hJf, hJm, hJs⟩ := slJuxtStep_core (Cat := Cat) (leg := leg) (Dc := Dc) (Bc := Bc) (Lc := Lc) ops
    hD hB hL x₁.2 (x₁.1, (r.leafRun ops cT d).2)
  have e₂ : x₂ = slJuxtStep ops x₁.2 (x₁.1, (r.leafRun ops cT d).2) := rfl
  rw [← e₂] at hJe hJf hJm hJs
  have e₁ : r.Extends x₁.1 := extends_trans h₀ g₁.ext
  refine ⟨extends_trans (extends_trans e₁ hJe) g₃.ext, fun hF => g₃.forms (hJf (g₁.forms (hF₀ hF))),
    fun _ _ => g₃.map hJm, fun Rf hR hF hb hρ => ?_⟩
  have hR₂ : x₂.1.Extends Rf := extends_trans g₃.ext hR
  have hR₁ : x₁.1.Extends Rf := extends_trans hJe hR₂
  have hR₀ : s₀.Extends Rf := extends_trans g₁.ext hR₁
  have cL := hLr.step Rf (extends_trans hLs₀ hR₀) hF ((show Record.MapShape Cat c r (r.bigonForm d).map from hb))
  have cL' : BCritOK Cat leg K Dc Bc Lc Rf r s₀ := fun j h1 h2 hlt e hej hce =>
    cL j h1 (by rw [← he']; exact h2) hlt e hej hce
  have c₁ := g₁.step Rf hR₁ (hF₀ hF) (hρ.extend h₀)
  have c₂ := hJs Rf hR₂ ((hmE hb).extend hR₁) ((hmρ hρ).extend hR₁)
  have c₃ := g₃.step Rf hR (hJf (g₁.forms (hF₀ hF))) hJm
  exact bCritOK_trans g₃.ext.length_le (bCritOK_trans hJe.length_le
    (bCritOK_trans g₁.ext.length_le cL' c₁) c₂) c₃

/-- **The move for the term at an unshaded doubled leaf grows the record**, when the forms of the bigon and of the face
beyond are stored forms. -/
theorem bGrow_wlpStep (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r' : Record} {d : ℕ}
    (hbm : r.bigonForm d ∈ r.forms) (hρm : r.wlpFρ d ∈ r.forms)
    (h : wlpStep ops (leafEmission ops cT dT) r d = some r') : Record.BGrow Cat leg K Dc Bc Lc c r r' := by
  unfold wlpStep at h
  split at h
  · cases h
  next U cz th _ =>
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hx, hfo, hm, hst⟩ := wlpContent_bodies (Cat := Cat) (leg := leg) ops hD hB hL hw cT dT r d U
    ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
      readoutItems (((leafEmission ops cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2)))
  set x := wlpContent ops (leafEmission ops cT dT) r d U
    ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
      readoutItems (((leafEmission ops cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2)))
  refine ⟨⟨⟨_, hx.1.choose_spec⟩, ⟨_, hx.2.choose_spec⟩⟩, fun hF g hg => ?_, fun Rf hR hF => ?_⟩
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, -⟩ | rfl
    · refine (hF g hg).extend ?_
      exact ⟨⟨_, hx.1.choose_spec⟩, ⟨_, hx.2.choose_spec⟩⟩
    · refine (hm (hF _ hbm) (hF _ hρm)).extend ?_
      exact ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  · exact hst Rf ⟨hR.1, hR.2⟩ hF (hF _ hbm) (hF _ hρm)

end SymPlGH.Paper.Section14Composite
