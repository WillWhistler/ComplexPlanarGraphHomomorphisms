module

public import SymPlGH.Hardness.Ordinary.RootedCompile
public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQueryPostprocess
public import SymPlGH.Complexity.EncodingTransport

/-!
# Lemma 31.6 at the level of atoms

Lemma 31.6: if the signatures of a plane
Holant palette vanish unless all their arguments lie in one block, the
problem restricted to one block reduces to the problem. The palette is
compiled with a free root tied to every component (`RootedHolantCompile`);
the rooted value at a colour of the block is the restricted value, and the
rooted probe query (`rootedClassMixedFiniteQueryOn`, the identity
as bridge) computes it from the access of the binary labels.

* `restrictPresentation`: the palette on the colours of one block.
* `holant_restrictPresentation`: its value is that of `restrictBlock`.
* `atomPaletteAccess_restrict`: access of the restricted palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.MixedRootedClass
open scoped Classical BigOperators

variable {d d' : ℕ} {C B : Type}

section Values

variable {K : Type} [Field K]

/-- A signature read on the colours of one block. -/
def restrictDomainSignature (e : Fin d' → Fin d) (σ : SymPlGH.Statement.Signature K d) :
    SymPlGH.Statement.Signature K d' :=
  ⟨σ.arity, fun y => σ.table (e ∘ y)⟩

/-- The palette on the colours of one block. -/
def restrictDomainPalette (e : Fin d' → Fin d) (pal : Palette K d) : Palette K d' :=
  ⟨pal.left.map (restrictDomainSignature e), pal.right.map (restrictDomainSignature e)⟩

private theorem rowValue_cons_succ_aux {n : ℕ} (σ : SymPlGH.Statement.Signature K n)
    (side : List (SymPlGH.Statement.Signature K n)) {m : ℕ} (a : Fin m → Fin n)
    (label : ℕ) (ports : List (Fin m)) :
    rowValue (σ :: side) a ⟨label + 1, ports⟩ = rowValue side a ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- A row value over the restricted palette is the row value over the original palette at the
    mapped colours. -/
theorem rowValue_restrictDomain (e : Fin d' → Fin d) (side : List (SymPlGH.Statement.Signature K d))
    {m : ℕ} (a : Fin m → Fin d') (row : Row m) :
    rowValue (side.map (restrictDomainSignature e)) a row = rowValue side (e ∘ a) row := by
  induction side generalizing row with
  | nil => simp [rowValue]
  | cons σ side ih =>
    cases row with
    | mk label ports =>
      cases label with
      | zero =>
        cases σ with
        | mk arity table =>
          by_cases h : ports.length = arity
          · subst h
            simp [rowValue, restrictDomainSignature, List.get_eq_getElem, List.getElem_cons_zero]
            rfl
          · simp [rowValue, restrictDomainSignature, h, List.get_eq_getElem, List.getElem_cons_zero]
      | succ label =>
        rw [List.map_cons, rowValue_cons_succ_aux, rowValue_cons_succ_aux]
        exact ih ⟨label, ports⟩

/-- A row value over the block-restricted palette is the original row value times the indicator
    that all its ports lie in the block. -/
theorem rowValue_restrictBlock (blockOf : C → B) (colour : Fin d → C) (β₀ : B)
    (side : List (SymPlGH.Statement.Signature K d)) {m : ℕ} (a : Fin m → Fin d) (row : Row m) :
    rowValue (side.map (restrictBlockSignature blockOf colour β₀)) a row =
      (if ∀ p ∈ row.ports, blockOf (colour (a p)) = β₀ then 1 else 0) * rowValue side a row := by
  induction side generalizing row with
  | nil => simp [rowValue]
  | cons σ side ih =>
    cases row with
    | mk label ports =>
      cases label with
      | zero =>
        cases σ with
        | mk arity table =>
          by_cases h : ports.length = arity
          · subst h
            have iff : (∀ i : Fin ports.length, blockOf (colour (a ports[(i : ℕ)])) = β₀) ↔
                ∀ p ∈ ports, blockOf (colour (a p)) = β₀ := by
              constructor
              · intro hall p hp
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
                exact hall ⟨i, hi⟩
              · intro hall i
                exact hall _ (List.getElem_mem _)
            simp only [rowValue, List.get_eq_getElem, List.length_map, List.length_cons,
              Nat.zero_lt_succ, dite_true]
            change (if _h : ports.length = ports.length then
                (if (∀ i : Fin ports.length, blockOf (colour (a ports[(i : ℕ)])) = β₀) then
                  table (fun i => a ports[(i : ℕ)]) else 0) else 0) =
              (if ∀ p ∈ ports, blockOf (colour (a p)) = β₀ then 1 else 0) *
                (if _h : ports.length = ports.length then table (fun i => a ports[(i : ℕ)]) else 0)
            simp only [dite_true, iff]
            split_ifs <;> simp
          · simp [rowValue, restrictBlockSignature, h, List.get_eq_getElem, List.getElem_cons_zero]
      | succ label =>
        rw [List.map_cons, rowValue_cons_succ_aux, rowValue_cons_succ_aux]
        exact ih ⟨label, ports⟩

/-- A product of row values over the block-restricted palette is the original product times the
    indicator that all ports lie in the block. -/
theorem prod_rowValue_restrictBlock (blockOf : C → B) (colour : Fin d → C) (β₀ : B)
    (side : List (SymPlGH.Statement.Signature K d)) {m : ℕ} (a : Fin m → Fin d) (rows : List (Row m)) :
    (rows.map (rowValue (side.map (restrictBlockSignature blockOf colour β₀)) a)).prod =
      (if ∀ p ∈ sidePorts rows, blockOf (colour (a p)) = β₀ then 1 else 0) *
        (rows.map (rowValue side a)).prod := by
  induction rows with
  | nil => simp [sidePorts]
  | cons row rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, rowValue_restrictBlock]
    have split : (∀ p ∈ sidePorts (row :: rest), blockOf (colour (a p)) = β₀) ↔
        (∀ p ∈ row.ports, blockOf (colour (a p)) = β₀) ∧
          ∀ p ∈ sidePorts rest, blockOf (colour (a p)) = β₀ := by
      simp [sidePorts, List.flatMap_cons, or_imp, forall_and]
    by_cases h1 : ∀ p ∈ row.ports, blockOf (colour (a p)) = β₀
    · by_cases h2 : ∀ p ∈ sidePorts rest, blockOf (colour (a p)) = β₀
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (split.mpr ⟨h1, h2⟩)]
        ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (split.mp h).2)]
        ring
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (split.mp h).1)]
      ring

/-- **The restricted palette has the value of `restrictBlock`** on every
well-formed code: an assignment survives exactly when every edge lies in
the block, since every edge is a left port. -/
theorem holant_restrictDomain (blockOf : C → B) (colour : Fin d → C) (β₀ : B)
    (e : Fin d' ≃ {x : Fin d // blockOf (colour x) = β₀}) (pal : Palette K d) (code : RawCode)
    (wf : code.WellFormed pal) :
    holant (restrictDomainPalette (fun y => (e y).val) pal) code =
      holant (restrictBlock pal blockOf colour β₀) code := by
  unfold holant restrictDomainPalette restrictBlock
  simp only [prod_rowValue_restrictBlock]
  have rows (a' : Fin code.edgeCount → Fin d') (rs : List (Row code.edgeCount))
      (side : List (SymPlGH.Statement.Signature K d)) :
      (rs.map (rowValue (side.map (restrictDomainSignature (fun y => (e y).val))) a')).prod =
        (rs.map (rowValue side ((fun y => (e y).val) ∘ a'))).prod := by
    congr 1
    exact List.map_congr_left (fun row _ => rowValue_restrictDomain _ side a' row)
  simp only [rows]
  let ok (a : Fin code.edgeCount → Fin d) : Prop := ∀ edge, blockOf (colour (a edge)) = β₀
  have leftAll (a : Fin code.edgeCount → Fin d) :
      (∀ p ∈ sidePorts code.left, blockOf (colour (a p)) = β₀) ↔ ok a := by
    constructor
    · intro h edge
      exact h edge (List.count_pos_iff.mp (by rw [wf.2.2.1 edge]; exact one_pos))
    · intro h p _
      exact h p
  have rightOf (a : Fin code.edgeCount → Fin d) (h : ok a) :
      ∀ p ∈ sidePorts code.right, blockOf (colour (a p)) = β₀ := fun p _ => h p
  have term (a : Fin code.edgeCount → Fin d) :
      ((if ∀ p ∈ sidePorts code.left, blockOf (colour (a p)) = β₀ then (1 : K) else 0) *
          (code.left.map (rowValue pal.left a)).prod) *
        ((if ∀ p ∈ sidePorts code.right, blockOf (colour (a p)) = β₀ then (1 : K) else 0) *
          (code.right.map (rowValue pal.right a)).prod) =
      if ok a then (code.left.map (rowValue pal.left a)).prod *
        (code.right.map (rowValue pal.right a)).prod else 0 := by
    by_cases h : ok a
    · rw [ite_eq_left ((leftAll a).mpr h), ite_eq_left (rightOf a h), ite_eq_left h]
      ring
    · have hl : ¬ ∀ p ∈ sidePorts code.left, blockOf (colour (a p)) = β₀ := fun hl => h ((leftAll a).mp hl)
      rw [ite_eq_right hl, ite_eq_right h]
      ring
  simp only [term]
  symm
  rw [← Finset.sum_filter]
  let lift : (Fin code.edgeCount → Fin d') ≃ {a : Fin code.edgeCount → Fin d // ok a} :=
    { toFun := fun a' => ⟨fun x => (e (a' x)).val, fun x => (e (a' x)).property⟩
      invFun := fun a x => e.symm ⟨a.val x, a.property x⟩
      left_inv := fun a' => by funext x; simp
      right_inv := fun a => by ext x; simp }
  rw [Finset.sum_subtype (p := ok) (Finset.univ.filter ok) (fun a => by simp [ok])]
  exact (Fintype.sum_equiv lift _ _ (fun _ => rfl)).symm

end Values

section Access

/-- A row is valid for the palette restricted along a domain map exactly when it is valid for the
    original palette. -/
theorem rowValid_restrictDomain {K : Type} [Field K] (e : Fin d' → Fin d)
    (side : List (SymPlGH.Statement.Signature K d)) {m : ℕ} (row : Row m) :
    row.Valid (side.map (restrictDomainSignature e)) ↔ row.Valid side := by
  unfold Row.Valid
  simp [List.get_eq_getElem, restrictDomainSignature]

/-- **The palette of one block**, on its colours numbered by `e`. -/
def restrictPresentation (pal : SymPlGH.Statement.Presentation d) (blockOf : C → B)
    (colour : Fin d → C) (β₀ : B) (e : Fin d' ≃ {x : Fin d // blockOf (colour x) = β₀}) :
    SymPlGH.Statement.Presentation d' where
  K := pal.K
  field := pal.field
  algebra := pal.algebra
  dimension := pal.dimension
  coordinates := pal.coordinates
  intoQbar := pal.intoQbar
  palette := restrictDomainPalette (fun y => (e y).val) pal.palette

variable {h b : ℕ} [Fintype C]

/-- **(Lemma 31.6) at the level of atoms.** Let the plane Holant problem of
`pal` compile, with a free root and block ties, into binary graphs over the
labels `M` satisfying a promise closed under probes, and let those labels
have access to `host`, the identity among them. Then the palette of every
block has access to `host`. The block structure enters only through the
compilation: its value identity needs the signatures to vanish unless all
their arguments share a block. -/
theorem atomPaletteAccess_restrict (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation d) (F : PlanarCounting.Statement.ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (ι : pal.K →+* F.K) (colour : Fin d → C) (blockOf : C → B)
    (good : MixedCode → Prop) (compile : RootedHolantCompileOn good pal F M ι colour blockOf)
    (access : BinaryPaletteAccessOn good host F M)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (closed : BlockRestriction.ProbeClosed good b bridge)
    (recode : Program F.K pal.K (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding pal))
    (hrecode : ∀ x, recode.run (ι x) = x)
    (β₀ : B) (e : Fin d' ≃ {x : Fin d // blockOf (colour x) = β₀}) (c₀ : C) (hc : blockOf c₀ = β₀) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host (restrictPresentation pal blockOf colour β₀ e) := by
  obtain ⟨comp⟩ := compile
  obtain ⟨query⟩ := access
  let palR := restrictPresentation pal blockOf colour β₀ e
  let rgood : ℕ × MixedCode → Prop := fun p => RootedValid b p ∧ good p.2
  let rootedEnc := (BitEncoding.nat.prod MixedCode.encoding).toFinEncoding
  let lift : PlaneInput palR → PlaneInput pal := fun input =>
    ⟨input.val, ⟨fun row hrow => (rowValid_restrictDomain _ pal.palette.left row).mp (input.property.1.1 row hrow),
      fun row hrow => (rowValid_restrictDomain _ pal.palette.right row).mp (input.property.1.2.1 row hrow),
      input.property.1.2.2.1, input.property.1.2.2.2⟩, input.property.2⟩
  let transform : PlaneInput palR → {p : ℕ × MixedCode // rgood p} :=
    fun input => ⟨comp.writer.run (lift input), comp.valid (lift input)⟩
  let prog : Program (PlaneInput palR) {p : ℕ × MixedCode // rgood p} (planeInputBitEncoding palR)
      (SymPlGH.BitEncoding.restrict rootedEnc rgood) :=
    { run := transform
      outputSize := PolynomialOutputSize.transport_encoding lift transform (fun _ => rfl) (fun _ => rfl)
        comp.writer.outputSize
      polytime := PolytimeComputable.transport_encoding lift transform (fun _ => rfl) (fun _ => rfl)
        comp.writer.polytime }
  have value (input : PlaneInput palR) :
      rootedClassValue M id c₀ (transform input).val = ι (planarHolantTarget palR input) := by
    change rootedClassValue M id c₀ (comp.writer.run (lift input)) = ι (holant palR.palette input.val)
    rw [comp.value (lift input) c₀, hc]
    congr 1
    exact (holant_restrictDomain blockOf colour β₀ e pal.palette input.val (lift input).property.1).symm
  let pars : ProgramParsimonious (planeInputBitEncoding palR) (SymPlGH.BitEncoding.restrict rootedEnc rgood)
      (fun input => ι (planarHolantTarget palR input)) (fun p => rootedClassValue M id c₀ p.val) :=
    { transformProgram := prog
      correct := fun input => value input }
  let q1 := (ProgramRecovery.ofParsimonious (numberFieldEncoding F.planarHomBasis).toFinEncoding
    pars).toStructuredFiniteQuery 0
  have q1' := (q1.postprocessSource recode).changeSemantics
    (source' := planarHolantTarget palR) (funext fun input => hrecode _) rfl
  have bridgeId : ∀ x y, M bridge x y = if (id x : C) = id y then (1 : F.K) else 0 := bridgeRead
  let q2 := rootedClassMixedFiniteQueryOn rgood (fun _ hp => by exact hp.1) F.planarHomBasis M id bridge 1
    one_ne_zero bridgeId c₀ good
    (fun p hp word probes => closed.attach p hp.2 hp.1 word (fun probe m => (probes probe m).2))
  exact ⟨query.comp (q2.comp q1')⟩

end Access

end SymPlGH.Hardness.Ordinary
