module

public import SymPlGH.Hardness.Sorted.Writer.OpenValue
public import SymPlGH.Hardness.Sorted.Writer.OpenRows
public import SymPlGH.Hardness.Sorted.Writer.OpenFibre
public import SymPlGH.Problem.Mixed.MixedTriangleFrame
public import PlanarHom.PlanarCofacialAugmentation
public import PlanarHom.IncidenceEmbedding

/-!
# The open graph writer

Lemma 21.5 and Theorem 27.1: the binary table of a plane
two-terminal graph over binary labels, with its terminals on the outer face,
is realized by a one-shore plane gadget over every palette holding the labels
and `eq3` on the left and the identity binary on the right
(`realized_of_placedBinaryValue`). The graph with an added edge between the
terminals is plane; its computed rotation with every edge subdivided is a
plane map whose boundary row is the new vertex of the added edge, and the
boundary value lies in the term class of realized tensors
(`SymPlGH.Geometry.boundaryValue_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Hardness.Sorted.Cycles
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.MixedTriangles
open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes (CubeMatrix)
open scoped Classical

/-- The graph with the terminal edge first. -/
def withTerminalEdge (g : Code) (u v : Fin g.vertices) (l : ℕ) : MixedCode :=
  ⟨g.vertices, (u.val, v.val, l) :: g.binary, []⟩

variable {b t : ℕ}

/-- Adding the terminal edge to a valid graph gives a valid graph over one more label. -/
theorem withTerminalEdge_valid (g : Code) (valid : g.Valid b t) (u v : Fin g.vertices) :
    (withTerminalEdge g u v b).Valid (b + 1) 0 := by
  refine ⟨?_, by simp [withTerminalEdge]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨u.isLt, v.isLt, Nat.lt_succ_self b⟩
  · obtain ⟨h1, h2, h3⟩ := valid.1 x hx
    exact ⟨h1, h2, by omega⟩

/-- The terminal edge first, then the edges of the graph. -/
def termEdge (g : Code) : Fin (g.binary.length + 1) → Fin g.binary.length ⊕ Unit :=
  Fin.cases (.inr ()) (fun i => .inl i)

/-- The terminal edge numbering is injective. -/
theorem termEdge_injective (g : Code) : Function.Injective (termEdge g) := by
  intro x y h
  induction x using Fin.cases <;> induction y using Fin.cases <;> simp_all [termEdge]

/-- The terminal pins read the colour `x` at `pin false` and `y` at `pin true`. -/
theorem pins_iff {C V : Type} (pin : Bool ↪ V) (σ : V → C) (x y : C) :
    (∀ j, σ (pin j) = (fun side : Bool => if side then y else x) j) ↔
      σ (pin false) = x ∧ σ (pin true) = y := by
  constructor
  · intro h; exact ⟨h false, h true⟩
  · rintro ⟨h0, h1⟩ j; cases j <;> simpa

/-- **The open graph writer** (for Theorem 37.6). -/
theorem realized_of_placedBinaryValue {F : Type} [Field F] {d e b : ℕ} (cube : Fin d ≃ Cube e)
    (emb : F →+* ℂ) (palette : Palette F d) (Ms : Fin b → CubeMatrix e F)
    (hM : ∀ l, LeftHas cube emb palette 2 (ofBinary ((Ms l).map emb)))
    (heq : LeftHas cube emb palette 3 eq3) (I : IdentityRight palette)
    {B : CubeMatrix e F} (hB : PlacedBinaryValue (Set.range Ms) ∅ B) :
    Realized cube emb palette 2 (ofBinary (B.map emb)) := by
  obtain ⟨b', t, M, A, hMn, hA, g, pin, valid, D, scale, hout, rfl⟩ := hB
  have htri : g.triangles = [] := by
    rcases h : g.triangles with _ | ⟨w, ws⟩
    · rfl
    · exact absurd (hA ⟨triangleLabel w, (valid.2 w (by simp [h])).2⟩) (Set.notMem_empty _)
  have huv : pin false ≠ pin true := fun h => Bool.false_ne_true (pin.injective h)
  have hv := withTerminalEdge_valid g valid (pin false) (pin true)
  have hH := hout.withEdge_planar (by simp [huv])
  have hplanar : (withTerminalEdge g (pin false) (pin true) b').PlanarValid (b' + 1) 0 := by
    rw [planarValid_iff _ hv]
    refine MultiGraph.IncidenceEmbedding.planar ⟨⟨Sum.inl, Sum.inl_injective⟩,
      ⟨fun i => (termEdge g i).elim (fun j => .inl (.inl j)) (fun _ => .inr ()), ?_⟩, ?_, ?_⟩ hH
    · intro x y h
      apply termEdge_injective g
      revert h
      induction x using Fin.cases <;> induction y using Fin.cases <;> simp [termEdge]
    · intro i
      induction i using Fin.cases
      · rfl
      · rfl
    · intro i
      induction i using Fin.cases
      · rfl
      · rfl
  set gp := withTerminalEdge g (pin false) (pin true) b' with hgp
  let rot : Equiv.Perm (Fin (2 * (g.binary.length + 1))) := rotOf gp hv
  have hdm : (dartMap rot).IsPlanar := by
    rw [show dartMap rot = SymPlGH.Medial.computedRotationMap gp hv from rfl]
    exact SymPlGH.Medial.computedRotationMap_isPlanar gp hplanar
  let rows : List (List (Fin (2 * (g.binary.length + 1)))) := rowsOf gp hv
  have hrows : SymPlGH.Source.Rows.VertexRows rot rows := vertexRows_rotOf gp hv
  let lab : Fin g.binary.length → Fin b' := fun i =>
    ⟨(g.binary.get i).2.2, (valid.1 _ (List.get_mem _ _)).2.2⟩
  let W : Fin g.binary.length → CubeMatrix e ℂ := fun i => (M (lab i)).map emb
  have members : ∀ p ∈ subInterior rot (rows) W,
      Realized cube emb palette p.1.length p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨k, hk⟩ := hMn (lab i)
      have h := Realized.of_leftHas (hM k)
      rw [hk] at h
      exact h
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      simpa [vRow] using realized_allEq I heq r.length
  have hb := SymPlGH.Geometry.boundaryValue_mem (realized_term_class I heq) (subCode_isPlanar rot hdm)
    (bRow rot) (subInterior rot (rows) W) (by
      have h := subRows (rows) hrows
      have he : (subInterior rot (rows) W).map Prod.fst =
          List.ofFn (eRow rot) ++ (rows).map (vRow rot) := by
        simp only [subInterior, List.map_append, List.map_ofFn]
        congr 1
        rw [List.map_map]
        rfl
      rw [he]
      exact h) members
  have hr := hb.rotate
  let host : Fin (2 * (g.binary.length + 1)) → Fin g.vertices := hostOf gp hv
  have hcyc : ∀ a c : Fin (2 * (g.binary.length + 1)), rot.SameCycle a c ↔ host a = host c :=
    rotOf_sameCycle gp hv
  have hsrc0 : host (srcDart (0 : Fin (g.binary.length + 1))) = pin false :=
    (SymPlGH.Medial.computedRotationDartHost_second gp hv (show Fin gp.edges.length from (0 : Fin (g.binary.length + 1)))).trans (Fin.ext rfl)
  have hdst0 : host (dstDart (0 : Fin (g.binary.length + 1))) = pin true :=
    (SymPlGH.Medial.computedRotationDartHost_first gp hv (show Fin gp.edges.length from (0 : Fin (g.binary.length + 1)))).trans (Fin.ext rfl)
  have hsrc : ∀ i : Fin g.binary.length, host (srcDart i.succ) =
      ⟨(g.binary.get i).1, (valid.1 _ (List.get_mem _ _)).1⟩ := fun i =>
    (SymPlGH.Medial.computedRotationDartHost_second gp hv (show Fin gp.edges.length from i.succ)).trans (Fin.ext rfl)
  have hdst : ∀ i : Fin g.binary.length, host (dstDart i.succ) =
      ⟨(g.binary.get i).2.1, (valid.1 _ (List.get_mem _ _)).2.1⟩ := fun i =>
    (SymPlGH.Medial.computedRotationDartHost_first gp hv (show Fin gp.edges.length from i.succ)).trans (Fin.ext rfl)
  have hval : ∀ x y : Cube e, emb (g.pinnedValue M A pin (fun side => if side then y else x)) =
      (Fintype.card (Cube e) : ℂ) ^ Fintype.card {v // v ∉ Set.range host} *
        SymPlGH.Geometry.bval (subCode rot) (bRow rot) (subInterior rot (rows) W) [y, x] := by
    intro x y
    rw [bval_subCode rot hrows W]
    have hs := sum_comp_host_of rot host hcyc
      (fun ρ => if [ρ (dstDart 0), ρ (srcDart 0)] = [y, x] then
        ∏ i, W i (ρ (srcDart i.succ)) (ρ (dstDart i.succ)) else 0)
    refine Eq.trans ?_ (hs.trans ?_)
    swap
    · congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases h1 : ∀ d, ρ (rot d) = ρ d <;> by_cases h2 : [ρ (dstDart 0), ρ (srcDart 0)] = [y, x] <;>
        simp [h1, h2]
    unfold Code.pinnedValue
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only []
    rw [hsrc0, hdst0]
    simp only [hsrc, hdst, pins_iff, htri, List.map_nil, List.prod_nil, mul_one]
    have hcond : ([σ (pin true), σ (pin false)] = [y, x]) ↔ (σ (pin false) = x ∧ σ (pin true) = y) := by
      simp [and_comm]
    simp only [hcond]
    split_ifs
    · conv_lhs => rw [← List.ofFn_get g.binary]
      rw [List.map_ofFn, List.prod_ofFn, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := valid.1 _ (List.get_mem g.binary i)
      simp only [Function.comp_apply, binaryValue, hi, and_self, dite_true, W, lab, Matrix.map_apply]
    · simp
  have hN : ((Fintype.card (Cube e) : ℕ) : F) ≠ 0 := by
    intro h
    have := congrArg emb h
    simp only [map_natCast, map_zero, Nat.cast_eq_zero, Fintype.card_ne_zero] at this
  refine (hr.smul (scale.val * ((Fintype.card (Cube e) : F) ^
      Fintype.card {v // v ∉ Set.range host})) (mul_ne_zero scale.ne_zero (pow_ne_zero _ hN))).congr
    fun l hl => ?_
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by rw [hl]; rfl)
  simp only [ofBinary, List.getD_cons_zero, List.getD_cons_succ, Matrix.map_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, map_mul, map_pow, map_natCast, hval]
  simp [List.rotate_cons_succ]
  ring

end SymPlGH.Hardness.Sorted.Writer
