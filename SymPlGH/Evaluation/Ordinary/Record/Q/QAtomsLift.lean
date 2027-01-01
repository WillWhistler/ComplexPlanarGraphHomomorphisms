module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueLink

/-!
# An expression over the atoms it contains

Lemma 17.27 (Clifford summands: the contraction of a closed expression reads only the tables of the atoms that
occur in it) and Lemma 17.27.

An expression whose atoms all satisfy a property is an expression over the atoms with the property (`PExpr.liftIn`),
in particular over the atoms it contains (`AtomsOf`, `PExpr.liftAtoms`). The lift has the same fresh variables, output
variables, printed port variables and layers (`nOut_liftIn`, `outI_liftIn`, `emitE_liftIn`, `layers_liftIn`), so the
same printed bit data and Q template (`qSkelOf_liftIn`, `qTemplateOf_liftIn`), and the same value
(`value_liftIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Strand
open scoped Kronecker

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (P : A → Prop)

/-- **An expression over the atoms with a property**, when every atom of the expression has it. -/
def PExpr.liftIn : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), (∀ a ∈ PExpr.atoms e, P a) →
    PExpr {a // P a} (fun a => inp a.1) (fun a => out a.1) u v
  | _, _, .atom a, h => PExpr.atom (inp := fun b : {a // P a} => inp b.1) (out := fun b : {a // P a} => out b.1)
      (⟨a, h a (by simp [PExpr.atoms])⟩ : {a // P a})
  | _, _, .id w, _ => .id w
  | _, _, .comp f g, h => .comp (PExpr.liftIn f fun a ha => h a (List.mem_append_left _ ha))
      (PExpr.liftIn g fun a ha => h a (List.mem_append_right _ ha))
  | _, _, .tensor f g, h => .tensor (PExpr.liftIn f fun a ha => h a (List.mem_append_left _ ha))
      (PExpr.liftIn g fun a ha => h a (List.mem_append_right _ ha))

/-- **The atoms of an expression.** -/
abbrev AtomsOf {u v : List (Fin n)} (e : PExpr A inp out u v) : Type := {a : A // a ∈ PExpr.atoms e}

/-- **An expression over the atoms it contains.** -/
abbrev PExpr.liftAtoms {u v : List (Fin n)} (e : PExpr A inp out u v) :
    PExpr (AtomsOf e) (fun a => inp a.1) (fun a => out a.1) u v :=
  PExpr.liftIn (· ∈ PExpr.atoms e) e fun _ h => h

variable {P} (nb : Fin n → ℕ)

/-- Lifting an expression into the atoms it contains preserves its number of outputs. -/
theorem nOut_liftIn : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (h : ∀ a ∈ PExpr.atoms e, P a),
    PExpr.nOut nb (PExpr.liftIn P e h) = PExpr.nOut nb e
  | _, _, .atom _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    simp only [PExpr.liftIn, PExpr.nOut, nOut_liftIn f, nOut_liftIn g]
  | _, _, .tensor f g, h => by
    simp only [PExpr.liftIn, PExpr.nOut, nOut_liftIn f, nOut_liftIn g]

/-- Lifting an expression into its atoms preserves the output indices. -/
theorem outI_liftIn : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (h : ∀ a ∈ PExpr.atoms e, P a) (c : ℕ)
    (ι : WordBit nb u → ℕ), PExpr.outI nb (PExpr.liftIn P e h) c ι = PExpr.outI nb e c ι
  | _, _, .atom _, _, _, _ => rfl
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp f g, h, c, ι => by
    simp only [PExpr.liftIn, PExpr.outI, outI_liftIn f, outI_liftIn g, nOut_liftIn]
  | _, _, .tensor f g, h, c, ι => by
    simp only [PExpr.liftIn, PExpr.outI, outI_liftIn f, outI_liftIn g, nOut_liftIn]

/-- Lifting an expression into its atoms preserves the emitted ports. -/
theorem emitE_liftIn : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (h : ∀ a ∈ PExpr.atoms e, P a) (c : ℕ)
    (ι : WordBit nb u → ℕ), emitE nb (PExpr.liftIn P e h) c ι = emitE nb e c ι
  | _, _, .atom _, _, _, _ => rfl
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp f g, h, c, ι => by
    simp only [PExpr.liftIn, emitE, emitE_liftIn f, emitE_liftIn g, nOut_liftIn, outI_liftIn]
  | _, _, .tensor f g, h, c, ι => by
    simp only [PExpr.liftIn, emitE, emitE_liftIn f, emitE_liftIn g, nOut_liftIn]

/-- Lifting an expression into its atoms preserves its layers. -/
theorem layers_liftIn (s : Fin n → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v)
    (h : ∀ a ∈ PExpr.atoms e, P a),
    (PExpr.layers s (PExpr.liftIn P e h)).map (fun l => (l.1, l.2.1, l.2.2.1)) = PExpr.layers s e
  | _, _, .atom _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    simp only [PExpr.liftIn, PExpr.layers, List.map_append, layers_liftIn s f, layers_liftIn s g]
  | _, _, .tensor f g, h => by
    simp only [PExpr.liftIn, PExpr.layers, List.map_append, List.map_map, Function.comp_def]
    rw [layers_liftIn s f]
    congr 1
    rw [← layers_liftIn s g (fun a ha => h a (List.mem_append_right _ ha))]
    simp only [List.map_map, Function.comp_def]

variable {Oc : Type}

/-- **The lift of a closed expression has its printed bit data.** -/
theorem qSkelOf_liftIn (ocOf : A → Oc) (e : PExpr A inp out [] []) (h : ∀ a ∈ PExpr.atoms e, P a) :
    qSkelOf nb (fun a => ocOf a.1) (PExpr.liftIn P e h) = qSkelOf nb ocOf e := by
  have h1 := zip_layers_emitE nb (fun _ => 0) (fun a : {a // P a} => ocOf a.1) (PExpr.liftIn P e h)
  have h2 := zip_layers_emitE nb (fun _ => 0) ocOf e
  rw [emitE_liftIn] at h1
  have hl : (PExpr.layers (fun _ => 0) (PExpr.liftIn P e h)).map (fun l => ocOf l.2.2.1) =
      (PExpr.layers (fun _ => 0) e).map fun l => ocOf l.2.2 := by
    rw [← layers_liftIn (fun _ => 0) e h, List.map_map]
    rfl
  rw [hl, h2] at h1
  apply Prod.ext
  · show 1 + PExpr.nOut nb (PExpr.liftIn P e h) = 1 + PExpr.nOut nb e
    rw [nOut_liftIn]
  · exact h1.symm

/-- The layer entries after mapping the atoms. -/
theorem qLayerEntries_map {E B : Type} (shiftE : ℕ → E → E) (f : B → A) (atomQ : A → List (E × Bool)) :
    ∀ (Ls : List (ℕ × ℕ × B)) (base : ℕ),
      qLayerEntries shiftE (fun b => atomQ (f b)) Ls base =
        qLayerEntries shiftE atomQ (Ls.map fun l => (l.1, l.2.1, f l.2.2)) base
  | [], _ => rfl
  | l :: Ls, base => by
    simp only [qLayerEntries, List.map_cons, qLayerEntries_map shiftE f atomQ Ls (base + 1)]

/-- **The lift of a closed expression has its Q template.** -/
theorem qTemplateOf_liftIn {m R D nA nC : ℕ} [NeZero D] (sc : Fin n → ℕ)
    (atomQ : A → List (RefEntryL m R nA nC × Bool)) (ocOf : A → Oc) (e : PExpr A inp out [] [])
    (h : ∀ a ∈ PExpr.atoms e, P a) :
    qTemplateOf nb sc (fun a => atomQ a.1) (fun a => ocOf a.1) (PExpr.liftIn P e h) =
      qTemplateOf nb sc atomQ ocOf e := by
  unfold qTemplateOf
  rw [qSkelOf_liftIn, qLayerEntries_map shiftRefL Subtype.val atomQ, layers_liftIn]

/-- **The lift of an expression has its value.** -/
theorem value_liftIn {dim : Fin n → ℕ} {K : Type} [CommRing K]
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (h : ∀ a ∈ PExpr.atoms e, P a),
      PExpr.value dim (fun a : {a // P a} => M a.1) (PExpr.liftIn P e h) = PExpr.value dim M e
  | _, _, .atom _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    show PExpr.value dim (fun a : {a // P a} => M a.1) (PExpr.liftIn P g _) *
      PExpr.value dim (fun a : {a // P a} => M a.1) (PExpr.liftIn P f _) = PExpr.value dim M g * PExpr.value dim M f
    rw [value_liftIn M f, value_liftIn M g]
  | _, _, .tensor f g, h => by
    show (PExpr.value dim (fun a : {a // P a} => M a.1) (PExpr.liftIn P f _) ⊗ₖ
      PExpr.value dim (fun a : {a // P a} => M a.1) (PExpr.liftIn P g _)).submatrix _ _ =
        (PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix _ _
    rw [value_liftIn M f, value_liftIn M g]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
