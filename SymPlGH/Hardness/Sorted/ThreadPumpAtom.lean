module

public import SymPlGH.Hardness.Sorted.ThreadNetStart
public import SymPlGH.Hardness.Sorted.ThreadGadgetValue
public import SymPlGH.Hardness.Sorted.ThreadAtomNonzero
public import SymPlGH.Hardness.Sorted.ThreadAtomField
public import SymPlGH.Hardness.Sorted.PumpField
public import SymPlGH.Hardness.Sorted.SignatureMirror
public import SymPlGH.Hardness.Sorted.CyclesMirror

/-!
# Thread: the threaded atom of an exact table

Theorem 29.2 and Section 28. Let `t` be an exact
table of the sorted edge `B = κ · (phase · core · phase)` (the twin-phase
lift `D`) at two row marks of degree the period, read at the classes as
`G`, with nonzero compression at the block `l`. Then the compressed
threaded atom `T` of the threaded map of its gadget satisfies the threading identities with
`blockComp G` (crossing order when the thread returns to `r₁`, parallel
order when it ends at `r₂`), with a nonzero constant; `T` is not zero and
its values are algebraic (`exists_threadedAtom`).

* The class reading `G` is a nonzero multiple of the class-level table of
  the network of the gadget (`physical_eq_classTable`; the row classes are
  onto), so `blockComp G` is that multiple of the compressed tensor `compG`
  of the history (`compG_initParts`).
* The threading identities for `compT` against `compG` are `crossIdentity` / `parIdentity`
  with the ends of the thread (`ends_cross`, `ends_par`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadPumpAtom

open Channel PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Assembly
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

/-- The algebraic numbers, as a subfield of `ℂ`. -/
abbrev algField : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

/-- A complex number lies in the algebraic field exactly when it is algebraic. -/
theorem mem_algField {z : ℂ} : z ∈ algField ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- The algebraic field is closed under conjugation. -/
theorem conj_mem_algField {z : ℂ} (h : z ∈ algField) : conj z ∈ algField :=
  mem_algField.mpr ((mem_algField.mp h).algHom ((Complex.conjAe.restrictScalars ℚ).toAlgHom))

/-- Every embedded element of an exact field is algebraic. -/
theorem embedding_mem_algField (F : ExactFieldPresentation) (z : F.K) :
    F.complexEmbedding z ∈ algField :=
  mem_algField.mpr (F.isAlgebraic_complexEmbedding z)

section Moments

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- Every native moment is algebraic. -/
theorem nativeMoment_mem (s : Fin 2) (n : ℤ) (c : Fin q) : Pump.nativeMoment D s n c ∈ algField := by
  unfold Pump.nativeMoment
  refine Subfield.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Subfield.mul_mem _ (Subfield.one_mem _) ?_
    rw [Units.val_zpow_eq_zpow_val]
    refine Subfield.zpow_mem _ ?_ _
    unfold Pump.nativeAmplitude
    rw [Units.val_zpow_eq_zpow_val]
    exact Subfield.zpow_mem _ (embedding_mem_algField F _) _
  · refine Subfield.mul_mem _ (Subfield.zero_mem _) ?_
    rw [Units.val_zpow_eq_zpow_val]
    refine Subfield.zpow_mem _ ?_ _
    unfold Pump.nativeAmplitude
    rw [Units.val_zpow_eq_zpow_val]
    exact Subfield.zpow_mem _ (embedding_mem_algField F _) _
  · exact Subfield.zero_mem _

/-- Every phase moment is algebraic. -/
theorem phaseMoment_mem (w : Fin 2 → ℕ) (s : Fin 2) (n : ℤ) (c : Fin q) :
    Pump.phaseMoment D w s n c ∈ algField :=
  Subfield.mul_mem _ (natCast_mem _ _) (nativeMoment_mem D s n c)

end Moments

/-! ### Incident private vertices -/

section Incident

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]
  {O : Thread.OldRows ι} {h : ℕ} {H : Thread.History κ R h O.base} {π : Fin 4 ≃ Fin 4}

/-- A private vertex carrying a non-apex dart lies on an edge of the graph
without the apex. -/
theorem incident_of_dart (M : Thread.ThreadedMap O H π)
    (hM : ∀ v : M.W, ∃ z, M.vtx z = some (.inr v) ∧ M.kind z ≠ 4) (v : M.W) :
    ∃ ε, M.graph'.src ε = .inr v ∨ M.graph'.dst ε = .inr v := by
  obtain ⟨z, hz, h4⟩ := hM v
  cases ho : M.orient z
  · have ho' : M.orient (M.T.right z) = true := by rw [M.orient_right, ho]; rfl
    have h4' : M.kind (M.T.right z) ≠ 4 := by rw [M.kind_right]; exact h4
    refine ⟨M.mkEdge _ ho' h4', .inr ?_⟩
    apply Option.some_injective
    rw [M.some_dst]
    show M.vtx (M.T.right (M.T.right z)) = _
    rw [M.inv, hz]
  · refine ⟨M.mkEdge z ho h4, .inl ?_⟩
    apply Option.some_injective
    rw [M.some_src]
    exact hz

/-- The shores of the standard kinds: `K` and its conjugate from a row to a
part, the column tie between parts, the block tie between rows. -/
def stdSides : Fin 4 → Fin 2 × Fin 2 := ![(0, 1), (0, 1), (1, 1), (0, 0)]

/-- The shore of a vertex of a threaded map: `0` for the rows, `1` for the
parts. -/
def sideFn (M : Thread.ThreadedMap O H π) (v : Fin 4 ⊕ M.W) : Fin 2 :=
  match M.role v with
  | .inl _ => 0
  | .inr _ => 1

/-- Rows of the threaded map are on side zero. -/
theorem sideFn_row (M : Thread.ThreadedMap O H π) (q) : sideFn M (M.role.symm (.inl q)) = 0 := by
  simp [sideFn]

/-- Parts of the threaded map are on side one. -/
theorem sideFn_part (M : Thread.ThreadedMap O H π) (i) : sideFn M (M.role.symm (.inr i)) = 1 := by
  simp [sideFn]

/-- **Every edge of a threaded map runs between the shores of its kind.** -/
theorem map_sides (M : Thread.ThreadedMap O H π) (ε : M.Edge') :
    (sideFn M (M.graph'.src ε), sideFn M (M.graph'.dst ε)) = stdSides (M.kind' ε) := by
  set z := ε.1.1 with hz
  have ho : M.orient z = true := ε.1.2
  have h4 : M.kind z ≠ 4 := M.kind_ne ε
  have hs : ∀ u, M.vtx z = some u → M.graph'.src ε = u := fun u hu =>
    Option.some_injective _ ((M.some_src ε).trans hu)
  have hd : ∀ u, M.vtx (M.T.right z) = some u → M.graph'.dst ε = u := fun u hu =>
    Option.some_injective _ ((M.some_dst ε).trans hu)
  have hk' : ∀ j : Fin 4, M.kind z = j.castSucc → M.kind' ε = j := fun j h => (M.kind'_eq ε j).mpr h
  have hcases : M.kind z = 0 ∨ M.kind z = 1 ∨ M.kind z = 2 ∨ M.kind z = 3 := by
    have := (M.kind z).isLt
    rcases hk : M.kind z with ⟨n, hn⟩
    rw [hk] at h4
    interval_cases n <;> simp_all
  rcases hcases with hk | hk | hk | hk
  · have hrow : M.IsRow z := by
      unfold Thread.ThreadedMap.orient at ho
      simp only [hk] at ho
      simpa using ho
    obtain ⟨q, hq⟩ := hrow
    obtain ⟨i, hi⟩ := M.k_row z (.inl hk) q hq
    rw [hs _ hq, hd _ hi, sideFn_row, sideFn_part, hk' 0 hk]; rfl
  · have hrow : M.IsRow z := by
      unfold Thread.ThreadedMap.orient at ho
      simp only [hk] at ho
      simpa using ho
    obtain ⟨q, hq⟩ := hrow
    obtain ⟨i, hi⟩ := M.k_row z (.inr hk) q hq
    rw [hs _ hq, hd _ hi, sideFn_row, sideFn_part, hk' 1 hk]; rfl
  · obtain ⟨i, hi⟩ := M.t_part z hk
    obtain ⟨j, hj⟩ := M.t_part (M.T.right z) (by rw [M.kind_right]; exact hk)
    rw [hs _ hi, hd _ hj, sideFn_part, sideFn_part, hk' 2 hk]; rfl
  · obtain ⟨m, hm | hm⟩ := M.tie_all z hk
    · rw [hs _ (hm ▸ M.tie_src m), hd _ (hm ▸ M.tie_dst m), sideFn_row, sideFn_row, hk' 3 hk]; rfl
    · have h1 : M.vtx z = some (M.role.symm (.inl (Thread.rowOfNat O.base h (H.hub' m)))) := by
        rw [hm]; exact M.tie_dst m
      have h2 : M.vtx (M.T.right z) = some (M.role.symm (.inl (.inr m))) := by
        rw [hm, M.inv]; exact M.tie_src m
      rw [hs _ h1, hd _ h2, sideFn_row, sideFn_row, hk' 3 hk]; rfl

end Incident

/-! ### Conjugate moments -/

section Neg

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- The conjugate of a root of unity is its inverse. -/
theorem conj_eq_inv_of_pow {z : ℂ} {p : ℕ} (hp : 0 < p) (h : z ^ p = 1) : conj z = z⁻¹ := by
  have hn : ‖z‖ = 1 := by
    have : ‖z‖ ^ p = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hp.ne').mp this
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- The native moment of order `-n` is the conjugate of that of order `n`. -/
theorem nativeMoment_neg (s : Fin 2) (n : ℤ) (c : Fin q) :
    Pump.nativeMoment D s (-n) c = conj (Pump.nativeMoment D s n c) := by
  unfold Pump.nativeMoment
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [map_mul, map_one, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
    have hu : ((Pump.nativeAmplitude D x : ℂˣ) : ℂ) ^ D.period = 1 := by
      rw [← Units.val_pow_eq_pow_val, Pump.nativeAmplitude_pow_period, Units.val_one]
    rw [conj_eq_inv_of_pow D.period_pos hu, inv_zpow', zpow_neg]
  · simp
  · simp

/-- The phase moment of order `-n` is the conjugate of that of order `n`. -/
theorem phaseMoment_neg (w : Fin 2 → ℕ) (s : Fin 2) (n : ℤ) (c : Fin q) :
    Pump.phaseMoment D w s (-n) c = conj (Pump.phaseMoment D w s n c) := by
  unfold Pump.phaseMoment
  rw [nativeMoment_neg, map_mul, map_natCast]

end Neg

variable {l r : ℕ}

/-- **A drawn atom of arity four** at the block `blk`: a drawn signature on
the classes with the normalized phase moments of `D` and `w`, equal at the
block to `(w₀ w₁)^c` times the atom, every vertex of the sort `s₀`, the
ports on the row shore `0`, every private vertex on an edge. -/
def AtomDrawn {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (w : Fin 2 → ℕ) {k e a b d : ℕ} (lab : Fin q ≃ Lab k e × Fin a) {S : Type} (tag : Fin q → S)
    (s₀ : S) (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ)
    (sides : Fin b → Fin 2 × Fin 2) (cube : Fin d ≃ Cube e) (blk : Fin k) (f : Cycles.Tensor e) : Prop :=
  ∃ (c : ℕ) (sig : SymPlGH.Statement.Signature (Fin k → ℂ) d)
    (Dr : Pump.SignatureDrawing lab tag tables charge D.period (Pump.phaseMoment D w) cube sig),
    sig.arity = 4 ∧
    (∀ x : Fin sig.arity → Fin d,
      sig.table x blk = ((w 0 * w 1 : ℕ) : ℂ) ^ c * f (List.ofFn fun p => cube (x p))) ∧
    (∀ v, Dr.sort v = s₀) ∧ (∀ p, Dr.side (.inl p) = 0) ∧
    (∀ v : Dr.V, ∃ ε, Dr.graph.src ε = .inr v ∨ Dr.graph.dst ε = .inr v) ∧
    (∀ v : Dr.V, ∃ p, Relation.EqvGen (fun u u' => ∃ ε, Dr.graph.src ε = u ∧ Dr.graph.dst ε = u')
      (.inr v) (.inl p)) ∧
    ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε)

/-- **A drawn atom without its physical reading**: the fields of
`Pump.DrawnAtom` up to `portConnected`, in its order, the reading `reads` and
the read constants left out. -/
structure DrawnAtomCore {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (w : Fin 2 → ℕ) {k e a d b : ℕ} (lab : Fin q ≃ Lab k e × Fin a) {S : Type} (tag : Fin q → S)
    (s₀ : S) (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (cube : Fin d ≃ Cube e)
    (l₀ : Fin k) (tag₀ : Fin 2) (n : ℕ) (f : Cycles.Tensor e) where
  scale : ℂ
  scale_ne : scale ≠ 0
  scale_mem : ∃ c : F.K, F.complexEmbedding c = scale
  sig : SymPlGH.Statement.Signature (Fin k → ℂ) d
  arity : sig.arity = n
  table : ∀ x : Fin sig.arity → Fin d, sig.table x l₀ = scale * f (List.ofFn fun p => cube (x p))
  drawing : Pump.SignatureDrawing lab tag tables charge D.period (Pump.phaseMoment D w) cube sig
  single : ∀ v, drawing.sort v = s₀
  portSide : ∀ p, drawing.side (.inl p) = tag₀
  incident : ∀ v : drawing.V, ∃ ε, drawing.graph.src ε = .inr v ∨ drawing.graph.dst ε = .inr v
  portConnected : ∀ v : drawing.V, ∃ p, Relation.EqvGen
    (fun u u' => ∃ ε, drawing.graph.src ε = u ∧ drawing.graph.dst ε = u') (.inr v) (.inl p)

/-- **A drawn atom over a larger table family** (`AtomDrawn.transport`): the
kinds moved along `κ : Fin b₁ → Fin b` with the same tables and charges, the
sort that of a constant tag, the scale `(w₀ w₁)^c` the image of a natural
number. -/
theorem AtomDrawn.transport {F : ExactFieldPresentation} {q : ℕ} {D : TwinPhaseCompletionData F l r q q}
    {w : Fin 2 → ℕ} (hw : ∀ s, w s ≠ 0) {k e a d b₁ b : ℕ} {lab : Fin q ≃ Lab k e × Fin a}
    {tables₁ : Fin b₁ → Matrix (Fin q) (Fin q) ℂ} {charge₁ : Fin b₁ → ℤ}
    {sides₁ : Fin b₁ → Fin 2 × Fin 2} {cube : Fin d ≃ Cube e}
    {blk : Fin k} {f : Cycles.Tensor e}
    (h : AtomDrawn D w lab (fun _ => ()) () tables₁ charge₁ sides₁ cube blk f)
    {S : Type} (tag : Fin q → S) (s₀ : S) (htag : ∀ c, tag c = s₀)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (sides : Fin b → Fin 2 × Fin 2)
    (κ : Fin b₁ → Fin b) (hT : ∀ j, tables (κ j) = tables₁ j) (hC : ∀ j, charge (κ j) = charge₁ j)
    (hS : ∀ j, sides (κ j) = sides₁ j) :
    ∃ A : DrawnAtomCore D w lab tag s₀ tables charge cube blk 0 4 f,
      ∀ ε, (A.drawing.side (A.drawing.graph.src ε), A.drawing.side (A.drawing.graph.dst ε)) =
        sides (A.drawing.kind ε) := by
  obtain ⟨c, sig, Dr, har, htab, hsort, hside, hinc, hpc, hsd⟩ := h
  have hW : ((w 0 * w 1 : ℕ) : ℂ) ≠ 0 := by
    have := hw 0; have := hw 1; simp_all
  exact ⟨{ scale := ((w 0 * w 1 : ℕ) : ℂ) ^ c
           scale_ne := pow_ne_zero _ hW
           scale_mem := ⟨((w 0 * w 1 : ℕ) : F.K) ^ c, by rw [map_pow, map_natCast]⟩
           sig := sig
           arity := har
           table := htab
           drawing := Dr.transport (fun _ => rfl) hsort κ hT hC s₀ htag
           single := fun _ => rfl
           portSide := hside
           incident := hinc
           portConnected := hpc }, fun ε => (hsd ε).trans (hS _).symm⟩

/-- A drawn atom gives a drawn conjugate mirror, when the kinds of its
drawing have conjugate partners with the opposite charge. -/
theorem atomDrawn_mirror {F : ExactFieldPresentation} {q : ℕ} {D : TwinPhaseCompletionData F l r q q}
    {w : Fin 2 → ℕ} {k e a b d : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {S : Type} {tag : Fin q → S}
    {s₀ : S} {tables : Fin b → Matrix (Fin q) (Fin q) ℂ} {charge : Fin b → ℤ}
    {cube : Fin d ≃ Cube e} {blk : Fin k} {f : Cycles.Tensor e} (c : ℕ)
    (sig : SymPlGH.Statement.Signature (Fin k → ℂ) d)
    (Dr : Pump.SignatureDrawing lab tag tables charge D.period (Pump.phaseMoment D w) cube sig)
    (har : sig.arity = 4)
    (htab : ∀ x : Fin sig.arity → Fin d,
      sig.table x blk = ((w 0 * w 1 : ℕ) : ℂ) ^ c * f (List.ofFn fun p => cube (x p)))
    (hsort : ∀ v, Dr.sort v = s₀) (hside : ∀ p, Dr.side (.inl p) = 0)
    (hinc : ∀ v : Dr.V, ∃ ε, Dr.graph.src ε = .inr v ∨ Dr.graph.dst ε = .inr v)
    (hpc : ∀ v : Dr.V, ∃ p, Relation.EqvGen (fun u u' => ∃ ε, Dr.graph.src ε = u ∧ Dr.graph.dst ε = u')
      (.inr v) (.inl p))
    {sides : Fin b → Fin 2 × Fin 2}
    (hsd : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε))
    (mk : Fin b → Fin b) (hT : ∀ ε, tables (mk (Dr.kind ε)) = Pump.conjTable (tables (Dr.kind ε)))
    (hC : ∀ ε, charge (mk (Dr.kind ε)) = -charge (Dr.kind ε))
    (hS : ∀ ε, sides (mk (Dr.kind ε)) = sides (Dr.kind ε)) :
    AtomDrawn D w lab tag s₀ tables charge sides cube blk (Cycles.mirrorT f) := by
  refine ⟨c, Pump.mirrorSig sig, Dr.mirror mk hT hC (phaseMoment_neg D w), har, fun x => ?_,
    fun v => ?_, fun p => ?_, Pump.mirror_incident Dr mk hT hC (phaseMoment_neg D w) hinc,
    Pump.mirror_portConnected Dr mk hT hC (phaseMoment_neg D w) hpc, fun ε => ?_⟩
  · show conj (sig.table (x ∘ Fin.rev) blk) = _
    rw [htab, map_mul, map_pow, map_natCast]
    congr 1
    unfold Cycles.mirrorT
    congr 2
    rw [← Cycles.ofFn_comp_rev']
    rfl
  · exact hsort _
  · exact hside _
  · show (Dr.side ((Pump.revIndex sig.arity Dr.V).symm (Pump.revIndex sig.arity Dr.V (Dr.graph.src ε))),
        Dr.side ((Pump.revIndex sig.arity Dr.V).symm (Pump.revIndex sig.arity Dr.V (Dr.graph.dst ε)))) =
        sides (mk (Dr.kind ε))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (hsd ε).trans (hS ε).symm

/-- **The threaded atom of an exact table** (Theorem 29.2, with Lemma 28.8): the
compression at the block `l` of the class reading of a sorted exact table
satisfies the identity of the pump with the compressed threaded atom of its gadget, with a
nonzero constant; the atom is not zero and has algebraic values. -/
theorem exists_threadedAtom (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) {κ : F.K} (hκ : κ ≠ 0)
    (hper : D.period = P.period) (hleft : D.leftClass = P.rowClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    {k e a : ℕ} (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (G : Fin P.order × Fin P.order → ℂ)
    (hG : ∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y))
    (hnz : blockComp lab blk G ≠ 0) (w : Fin 2 → ℕ) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0)
    (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    {b d : ℕ} (tables : Fin b → Matrix (Fin P.order) (Fin P.order) ℂ) (tk : Fin 4 → Fin b)
    (htK : tables (tk 0) = Matrix.of fun i j => F.complexEmbedding (D.core i j))
    (htC : tables (tk 1) = fun i j => conj (F.complexEmbedding (D.core i j)))
    (htT : tables (tk 2) = fun i j => if Rc.cls i = Rc.cls j then 1 else 0)
    (htB : tables (tk 3) = Pump.blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : Fin P.order → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (cube : Fin d ≃ Cube e)
    (mk : Fin b → Fin b) (hmkT : ∀ j, tables (mk (tk j)) = Pump.conjTable (tables (tk j)))
    (hmkC : ∀ j, charge (mk (tk j)) = -charge (tk j)) (sides : Fin b → Fin 2 × Fin 2)
    (hsd : ∀ j, sides (tk j) = stdSides j) (hsm : ∀ j, sides (mk (tk j)) = sides (tk j)) :
    ∃ (T : Cycles.Tensor e) (C : ℂ), C ≠ 0 ∧ (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) ∧
      (∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x))) ∧
      (Thread.CrossIdentity (Thread.logWeight ρ) (fun x t y b => T [x, t, y, b]) C
          (fun x y => blockComp lab blk G (x, y)) ∨
        Thread.ParIdentity (Thread.logWeight ρ) (fun x t t' y => T [x, t, t', y]) C
          (fun x y => blockComp lab blk G (x, y))) ∧
      AtomDrawn D w lab tag s₀ tables charge sides cube blk T ∧
      AtomDrawn D w lab tag s₀ tables charge sides cube blk (Cycles.mirrorT T) := by
  classical
  have rowOnto : Function.Surjective P.rowClass := fun c => by
    have : 0 < Fintype.card {x // P.rowClass x = c} := P.row_card c ▸ P.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  -- the table is live
  have live : ∃ x y, t x y ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hnz
    have hG0 : G = 0 := by
      funext p
      obtain ⟨x, hx⟩ := rowOnto p.1
      obtain ⟨y, hy⟩ := rowOnto p.2
      have := hG x y
      rw [h0 x y, map_zero, hx, hy] at this
      exact this.symm
    rw [hG0, map_zero]
  obtain ⟨S, hdeg, hval, m, H, hH0, h0, π, hπ, M, hMinc, hMpc⟩ :=
    ThreadNetStart.exists_threadedMap_sorted Rc ht live (Pump.phaseMoment D w)
      ((w 0 * w 1 : ℕ) : ℂ) 0
  let O := S.oldRows (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0
  -- the class reading is a multiple of the class-level table
  let c0 : ℂ := F.complexEmbedding κ ^ Fintype.card S.E *
    ((w 0 : ℂ) ^ Fintype.card (Thread.GRows S.sort) * (w 1 : ℂ) ^ Fintype.card (Thread.GCols S.sort))
  have hc0 : c0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hκ)) (by simp [hw0, hw1])
  have hphys := Thread.physical_eq_classTable D scaled S w (by simp [hw0]) (by simp [hw1]) hdeg
    (by rw [hper])
  have hGCT : ∀ p, G p = c0 * (S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).classTable
      (K := fun a b => F.complexEmbedding (D.core a b))
      (fun v => O.weight (S.rowEq (.inr v)).val)
      (S.colWeight (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) p.1 p.2 := by
    intro p
    obtain ⟨x, hx⟩ := rowOnto p.1
    obtain ⟨y, hy⟩ := rowOnto p.2
    have e1 := hG x y
    rw [hval, Matrix.of_apply, hphys x y, hleft, hx, hy] at e1
    rw [← e1]
    simp only [c0, mul_assoc]
    rfl
  -- the compression is a multiple of the compressed tensor of the history
  have hcomp : ∀ x y, blockComp lab blk G (x, y) = c0 *
      Thread.compG H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) := by
    intro x y
    have e := Thread.GadgetNet.compG_initParts (R := Rc)
      (Γ := S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) H
      (fun v => O.weight (S.rowEq (.inr v)).val) _ hH0 (fun v => rfl) blk x y
    refine Eq.trans ?_ (congrArg (c0 * ·) e.symm)
    simp only [blockComp, LinearMap.coe_mk, AddHom.coe_mk, Thread.GadgetNet.classCompression,
      hGCT, Finset.mul_sum]
    rfl
  -- the values of the atom
  have hK : ∀ i j, (Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j ∈ algField :=
    fun i j => embedding_mem_algField F _
  have hKc : ∀ i j, conj ((Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j) ∈ algField :=
    fun i j => conj_mem_algField (hK i j)
  have hw : ∀ r c, O.weight r c ∈ algField := by
    intro r c
    simp only [O, Thread.SortedGadget.oldRows]
    split_ifs
    · exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
    · exact Subfield.zero_mem _
  have hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es := by
    rw [hH0]
    intro p hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, _, rfl⟩
  have hfld : ∀ col fld es, Thread.Part.trunk col fld es ∈ H.N 0 → ∀ c, fld c ∈ algField := by
    rw [hH0]
    intro col fld es hp c
    obtain ⟨c', -, he⟩ := List.mem_map.mp hp
    obtain ⟨-, h2, -⟩ := Thread.Part.trunk.inj he
    rw [← h2]
    exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
  -- the constants
  have hk : 0 < k := Fin.pos blk
  have ha : 0 < a := Fin.pos (lab ⟨0, P.order_pos⟩).2
  have hcc := Pump.thread_const_ne_zero (h := m) (e := e) ha hk
  obtain ⟨tw⟩ := Thread.Twist.exists_anti (R := Rc) hρ
  obtain ⟨⟨x₀, y₀⟩, hxy⟩ := Function.ne_iff.mp hnz
  have hg0 : Thread.compG H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
      (Thread.outerCl Rc O x₀ y₀) ≠ 0 := by
    intro e0; apply hxy; rw [hcomp, e0, mul_zero]; rfl
  have hC : (a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0 ≠ 0 := div_ne_zero hcc hc0
  -- the drawing hypotheses
  have hW : ((w 0 * w 1 : ℕ) : ℂ) ≠ 0 := by simp [hw0, hw1]
  obtain ⟨hr1, hr2, hrow, htrunk, hN0'⟩ := S.net_drawingHypotheses (R := Rc) (Pump.phaseMoment D w)
    hW 0 hdeg (period := D.period) (by rw [hper]) H hH0
  have hm0 : ∀ s, Pump.phaseMoment D w s 0 = fun _ => ((w 0 * w 1 : ℕ) : ℂ) :=
    fun s => Pump.phaseMoment_zero D w hwid s
  rcases hπ with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · -- crossing order
    let T := Pump.threadedAtomCross H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.crossIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_cross M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomCross_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    refine ⟨T, _, hC, ⟨![x₀, x₀, y₀, x₀], ?_⟩, fun x => ?_, Or.inl ⟨fun x t y b hw' => hI.zero x t y b hw',
      fun x y => ?_, fun x y => ?_⟩, ⟨Fintype.card M.W, _, Dr, rfl, fun x => rfl, fun v => rfl, hside,
        hinc, hMpc, hsdr⟩, atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, x₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) (blk, x) (blk, x) = _
      rw [hI.pure_zero x y, hcomp]
      field_simp
    · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !x i) = _
      rw [hI.pure_one x y, hcomp]
      field_simp
  · -- parallel order
    let T := Pump.threadedAtomPar H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.parIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_par M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomPar_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    refine ⟨T, _, hC, ⟨![x₀, x₀, y₀, y₀], ?_⟩, fun x => ?_, Or.inr ⟨fun x t t' y hw' => hI.zero x t t' y hw',
      fun x y => ?_, fun x y => ?_⟩, ⟨Fintype.card M.W, _, Dr, rfl, fun x => rfl, fun v => rfl, hside,
        hinc, hMpc, hsdr⟩, atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, y₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) (blk, x) (blk, y) = _
      rw [hI.pure_zero x y, hcomp]
      field_simp
    · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !y i) = _
      rw [hI.pure_one x y, hcomp]
      field_simp

end SymPlGH.Hardness.Sorted.ThreadPumpAtom
