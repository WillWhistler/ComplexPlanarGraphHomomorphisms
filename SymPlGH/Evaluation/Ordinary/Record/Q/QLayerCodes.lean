module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QRecordTemplate
public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueLink
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepData

/-!
# The coded layers of the comparison and test expressions

See Lemmas 17.27 and 17.26. The Q template of a closed expression
depends on the expression only through the slots and the codes of the atoms of its layers (`qTemplateOf_eq_codes`).
The slots and atoms of the layers (`PExpr.slotAtoms`) of the expressions that build the comparison and the test:

* a cast, the embedding into the atoms with their reflections, a copy and the embedding beside other atoms keep the
  slots (`slotAtoms_castP`, `slotAtoms_embedR`, `slotAtoms_copyAt`, `slotAtoms_embedL`);
* the reflection with every atom exchanged with its reflected copy reverses the layers and keeps the slots
  (`slotAtoms_flipR`); so does the reflected copy of an expression of padded layers, every tensor of which has a side
  without atoms (`PExpr.Padded`, `slotAtoms_reflectR`);
* the rotation by a word puts the nested cups of its letters first and their caps last, at the slots of the letters
  after them (`slotAtoms_rotWordE`, `tailsMap`);
* the decorated prefix states are padded (`padded_decorateL_prefixExpr`), and the coded layers of the decorated prefix
  state of the first groups are printed from their group codes (`compiledLayerCodesProgram_prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

/-! ## Slots and atoms of the layers -/

section Slots

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (s : Fin n → ℕ)

/-- **The slots and atoms of the layers of an expression.** -/
def PExpr.slotAtoms {u v : List (Fin n)} (e : PExpr A inp out u v) : List (ℕ × A) :=
  (PExpr.layers s e).map fun l => (l.1, l.2.2)

/-- Slots moved by `k`. -/
def shiftSlots {X : Type} (k : ℕ) (L : List (ℕ × X)) : List (ℕ × X) := L.map fun l => (k + l.1, l.2)

/-- The slot atoms of an atom expression are `[(0, a)]`. -/
theorem slotAtoms_atom (a : A) : PExpr.slotAtoms s (PExpr.atom (inp := inp) (out := out) a) = [(0, a)] := rfl

/-- An identity expression has no slot atoms. -/
theorem slotAtoms_id (w : List (Fin n)) : PExpr.slotAtoms s (PExpr.id (A := A) (inp := inp) (out := out) w) = [] := rfl

/-- The slot atoms of a composite are those of the two parts. -/
theorem slotAtoms_comp {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) :
    PExpr.slotAtoms s (.comp f g) = PExpr.slotAtoms s f ++ PExpr.slotAtoms s g := by
  simp [PExpr.slotAtoms, PExpr.layers]

/-- The slot atoms of a tensor product are those of the two parts, the second shifted. -/
theorem slotAtoms_tensor {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v') :
    PExpr.slotAtoms s (.tensor f g) = PExpr.slotAtoms s f ++ shiftSlots (strandLen s v) (PExpr.slotAtoms s g) := by
  simp [PExpr.slotAtoms, PExpr.layers, shiftSlots]

/-- Casting does not change the slot atoms. -/
theorem slotAtoms_castP {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : PExpr A inp out u v) :
    PExpr.slotAtoms s (castP hu hv e) = PExpr.slotAtoms s e := by
  subst hu; subst hv; rfl

/-- The slot atoms have one entry per occurrence. -/
theorem length_slotAtoms {u v : List (Fin n)} (e : PExpr A inp out u v) :
    (PExpr.slotAtoms s e).length = PExpr.occCount e := by
  simp [PExpr.slotAtoms, PExpr.length_layers]

/-- Embedding the atoms on the right embeds the slot atoms. -/
theorem slotAtoms_embedR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.slotAtoms s (PExpr.embedR e) = (PExpr.slotAtoms s e).map fun l => (l.1, Sum.inl l.2)
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    simp only [PExpr.embedR, slotAtoms_comp, slotAtoms_embedR f, slotAtoms_embedR g, List.map_append]
  | _, _, .tensor f g => by
    simp only [PExpr.embedR, slotAtoms_tensor, slotAtoms_embedR f, slotAtoms_embedR g, List.map_append, shiftSlots,
      List.map_map, Function.comp_def]

/-- Copying the atoms to a side copies the slot atoms. -/
theorem slotAtoms_copyAt (b : Bool) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.slotAtoms s (PExpr.copyAt b e) = (PExpr.slotAtoms s e).map fun l => (l.1, (b, l.2))
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    simp only [PExpr.copyAt, slotAtoms_comp, slotAtoms_copyAt b f, slotAtoms_copyAt b g, List.map_append]
  | _, _, .tensor f g => by
    simp only [PExpr.copyAt, slotAtoms_tensor, slotAtoms_copyAt b f, slotAtoms_copyAt b g, List.map_append,
      shiftSlots, List.map_map, Function.comp_def]

/-! ## Padded expressions -/

/-- **An expression of padded layers**: every tensor has a side without atoms. -/
def PExpr.Padded : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Prop
  | _, _, .atom _ => True
  | _, _, .id _ => True
  | _, _, .comp f g => PExpr.Padded f ∧ PExpr.Padded g
  | _, _, .tensor f g => PExpr.Padded f ∧ PExpr.Padded g ∧ (PExpr.occCount f = 0 ∨ PExpr.occCount g = 0)

/-- A composite is padded iff both parts are. -/
theorem padded_comp_iff {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) :
    PExpr.Padded (.comp f g) ↔ PExpr.Padded f ∧ PExpr.Padded g := Iff.rfl

/-- A tensor product is padded iff both parts are. -/
theorem padded_tensor_iff {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v') :
    PExpr.Padded (.tensor f g) ↔
      PExpr.Padded f ∧ PExpr.Padded g ∧ (PExpr.occCount f = 0 ∨ PExpr.occCount g = 0) := Iff.rfl

/-- Casting preserves paddedness. -/
theorem padded_castP {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : PExpr A inp out u v) :
    PExpr.Padded (castP hu hv e) ↔ PExpr.Padded e := by
  subst hu; subst hv; rfl

/-- An expression without atoms has the same input and output word. -/
theorem eq_of_occCount_zero : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PExpr.occCount e = 0 → u = v
  | _, _, .atom _, h => absurd h (by simp [PExpr.occCount])
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    simp only [PExpr.occCount, Nat.add_eq_zero_iff] at h
    exact (eq_of_occCount_zero f h.1).trans (eq_of_occCount_zero g h.2)
  | _, _, .tensor f g, h => by
    simp only [PExpr.occCount, Nat.add_eq_zero_iff] at h
    rw [eq_of_occCount_zero f h.1, eq_of_occCount_zero g h.2]

/-- An expression without occurrences has no slot atoms. -/
theorem slotAtoms_eq_nil {u v : List (Fin n)} (e : PExpr A inp out u v) (h : PExpr.occCount e = 0) :
    PExpr.slotAtoms s e = [] := by
  rw [← List.length_eq_zero_iff, length_slotAtoms, h]

/-- **The reflected copy of an expression of padded layers reverses the layers and keeps the slots.** -/
theorem slotAtoms_reflectR {u v : List (Fin n)} (e : PExpr A inp out u v) (h : PExpr.Padded e) :
    PExpr.slotAtoms s (PExpr.reflectR e) = (PExpr.slotAtoms s e).reverse.map fun l => (l.1, Sum.inr l.2) := by
  induction e with
  | atom _ => rfl
  | id _ => rfl
  | comp f g ihf ihg =>
    obtain ⟨hf, hg⟩ := (padded_comp_iff f g).1 h
    simp only [PExpr.reflectR, slotAtoms_comp, ihf hf, ihg hg, List.reverse_append, List.map_append]
  | tensor f g ihf ihg =>
    obtain ⟨hf, hg, h0 | h0⟩ := (padded_tensor_iff f g).1 h
    · have hu := eq_of_occCount_zero f h0
      subst hu
      simp only [PExpr.reflectR, slotAtoms_tensor, ihf hf, ihg hg, slotAtoms_eq_nil s f h0, List.reverse_nil,
        List.map_nil, List.nil_append, shiftSlots, List.map_reverse, List.map_map, Function.comp_def]
    · simp only [PExpr.reflectR, slotAtoms_tensor, ihf hf, ihg hg, slotAtoms_eq_nil s g h0, List.reverse_nil,
        List.map_nil, shiftSlots, List.append_nil]

/-- Copying preserves the occurrence count. -/
theorem occCount_copyAt (b : Bool) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.occCount (PExpr.copyAt b e) = PExpr.occCount e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp only [PExpr.copyAt, PExpr.occCount, occCount_copyAt b f, occCount_copyAt b g]
  | _, _, .tensor f g => by simp only [PExpr.copyAt, PExpr.occCount, occCount_copyAt b f, occCount_copyAt b g]

/-- Copying the atoms preserves paddedness. -/
theorem padded_copyAt (b : Bool) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.Padded (PExpr.copyAt b e) ↔ PExpr.Padded e
  | _, _, .atom _ => Iff.rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .comp f g => by simp only [PExpr.copyAt, PExpr.Padded, padded_copyAt b f, padded_copyAt b g]
  | _, _, .tensor f g => by
    simp only [PExpr.copyAt, PExpr.Padded, padded_copyAt b f, padded_copyAt b g, occCount_copyAt]

/-- **The layers of a test**: an expression of padded layers followed by its reflected copy. -/
theorem slotAtoms_test {w : List (Fin n)} (E : PExpr A inp out [] w) (hE : PExpr.Padded E) :
    PExpr.slotAtoms s (PExpr.comp (PExpr.embedR E) (PExpr.reflectR E)) =
      (PExpr.slotAtoms s E).map (fun l => (l.1, Sum.inl l.2)) ++
        (PExpr.slotAtoms s E).reverse.map fun l => (l.1, Sum.inr l.2) := by
  rw [slotAtoms_comp, slotAtoms_embedR, slotAtoms_reflectR s E hE]

end Slots

/-! ## Rotations by words -/

section Rotations

/-- **The map over the tails of a list**: every element with the list after it. -/
def tailsMap {X Y : Type} (f : List X → X → Y) : List X → List Y
  | [] => []
  | x :: l => f l x :: tailsMap f l

/-- The tails map is an index map over the drops of the list. -/
theorem tailsMap_eq_mapIdx {X Y : Type} (f : List X → X → Y) :
    ∀ l : List X, tailsMap f l = l.mapIdx fun k x => f (l.drop (k + 1)) x
  | [] => rfl
  | x :: l => by
    rw [tailsMap, tailsMap_eq_mapIdx f l, List.mapIdx_cons]
    rfl

variable {n : ℕ} {N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x]) (s : Fin n → ℕ)

end Rotations

/-! ## Templates from coded layers -/

section Codes

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ) {m R nA nC : ℕ} {Oc : Type}
  (sc : Fin n → ℕ) (atomQC : Oc → List (RefEntryL m R nA nC × Bool))
  (inW : Oc → ℕ) (outOffs : Oc → List (List ℕ)) (outBits : Oc → ℕ)

/-- **The Q template of coded layers**: the flagged entries of the codes of the layers at their slots, numbered in
order, and the bit data printed by the pass over the coded layers. -/
def qTemplateOfCodes (codes : List (ℕ × Oc)) : QTemplateL m R nA nC (QSkel Oc) :=
  (qCodedEntries shiftRefL atomQC codes 0, skelOfLayers inW outOffs outBits codes)

/-- **The Q template of a closed expression is the template of its coded layers** when the entries of its atoms are
those of their codes and the tables of the codes agree with the atoms. -/
theorem qTemplateOf_eq_codes (hs : ∀ x, 0 < sc x) (ocOf : A → Oc)
    (H : CodeTablesAgree inW outOffs outBits nb (inp := inp) (out := out) sc ocOf) (e : PExpr A inp out [] []) :
    qTemplateOf nb sc (fun a => atomQC (ocOf a)) ocOf e =
      qTemplateOfCodes atomQC inW outOffs outBits ((PExpr.slotAtoms sc e).map fun l => (l.1, ocOf l.2)) := by
  have h1 := qLayerEntries_coded shiftRefL atomQC ocOf (PExpr.layers sc e) 0
  have h2 := skelOfLayers_layers inW outOffs outBits nb sc hs H e
  simp only [PExpr.slotAtoms, List.map_map, Function.comp_def] at h1 h2 ⊢
  simp only [qTemplateOf, qTemplateOfCodes, h1, h2]

end Codes

/-! ## The coded layers of the decorated prefix states -/

section Prefix

open Ribbon SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (s : Fin T.letters → ℕ) {nC : ℕ} (f fr : ℕ → TagRefsL nC)

/-- A decorated cast expression is padded iff the decorated original expression is padded. -/
theorem padded_decorateL_castExpr {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) (i t : ℕ) :
    PExpr.Padded (decorateL f fr (castExpr hu hv e) i t) ↔ PExpr.Padded (decorateL f fr e i t) := by
  subst hu; subst hv; rfl

/-- Decorated layer expressions are padded. -/
theorem padded_decorateL_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) (i t : ℕ) :
    PExpr.Padded (decorateL f fr (layerExpr ρ l r op) i t) := by
  unfold layerExpr
  rw [decorateL_castExpr, padded_castP]
  simp only [decorateL, padded_tensor_iff]
  refine ⟨⟨trivial, ?_, Or.inl rfl⟩, trivial, Or.inr rfl⟩
  cases op with
  | read a => exact (padded_castP _ _ _).2 trivial
  | role k =>
    show PExpr.Padded (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) _ _)
    rw [decorateL_castExpr, padded_castP]
    exact (padded_castP _ _ _).2 trivial

/-- The decorated built expression is padded. -/
theorem padded_decorateL_foldl (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
      (∀ i t, PExpr.Padded (decorateL f fr e i t)) → Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      ∀ i t, PExpr.Padded (decorateL f fr e' i t)
  | [], w, e, w', e', he, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact he
  | ℓ :: Ls, w, e, w', e', he, h => by
    simp only [List.foldl_cons, buildStep] at h
    split_ifs at h with hfit
    · refine padded_decorateL_foldl w₀ Ls _ _ w' e' (fun i t => ?_) h
      refine (show PExpr.Padded _ ∧ PExpr.Padded _ from ⟨he i t, ?_⟩)
      exact (padded_decorateL_castExpr f fr _ _ _ _ _).2 (padded_decorateL_layerExpr ρ f fr _ _ _ _ _)
    · rw [foldl_buildStep_none (ρ := ρ)] at h
      exact absurd h (by simp)

/-- **The decorated prefix states are padded.** -/
theorem padded_decorateL_prefixExpr (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) (i t : ℕ) :
    PExpr.Padded (decorateL f fr (prefixExpr ρ e) i t) := by
  refine (show PExpr.Padded _ ∧ PExpr.Padded _ from ⟨?_, ?_⟩)
  · show PExpr.Padded (decorateL f fr (castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root))) i t)
    rw [decorateL_castExpr, padded_castP]
    exact (padded_castP _ _ _).2 trivial
  · refine (padded_decorateL_castExpr f fr _ _ _ _ _).2 ?_
    exact padded_decorateL_foldl ρ f fr [.even] _ [.even] (Expr.id _) w e (fun _ _ => trivial) hb _ _

/-- The slots and atoms of the labelled template of the first groups with one marker entry per atom. -/
def qPrefixSlots (groups : List (Group N W)) (j : ℕ) :
    List (ℕ × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))) :=
  (compiledTemplateSL ρ (stdConfig ρ.words) s (m := 1) (R := 1) (fun _ => [markEntry]) (fun _ => [markEntry])
    (groups.take j)).map fun e => (e.1.2.1, e.2.2.1)

/-- The layer code program on a prefix of the groups computes the prefix codes. -/
theorem compiledLayerCodesProgram_take (groups : List (Group N W)) (j : ℕ) :
    (compiledLayerCodesProgram ρ roleCode s).run ((groups.take j).map (encodeGroup roleCode)) =
      qPrefixSlots ρ s groups j := by
  simp only [compiledLayerCodesProgram, Program.comp_run, mapFramedList_run, compiledTemplateSLProgram_run,
    qPrefixSlots]
  exact List.map_congr_left fun e _ => layerCodeOfEntry_run e

/-- **The slots and atoms of the layers of the decorated prefix state of the first groups** are those of their
labelled template with marker entries. -/
theorem qPrefixSlots_eq (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    qPrefixSlots ρ s groups j = PExpr.slotAtoms s (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
      (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e) 0 0) := by
  have h := template_decorateL_prefixExpr ρ (stdConfig ρ.words) s (m := 1) (R := 1) (fun _ => [markEntry])
    (fun _ => [markEntry]) groups j e hb
  rw [couponsWithReaders_const, templateL_single] at h
  rw [qPrefixSlots, ← h, List.map_map, PExpr.slotAtoms]
  refine List.map_congr_left fun l _ => ?_
  simp [shiftRefL, placeEntryL, markEntry]

end Prefix

end SymPlGH.Evaluation.Ordinary.TypedRecord
