module

public import SymPlGH.Problem.HolantRootedValue
public import SymPlGH.Problem.Rooted.RootedMixedClassBridges

/-!
# The rooted planar compiler of a palette of drawn signatures

Theorem 28.6 for a palette whose signatures
vanish unless all their arguments lie in one block. Every drawing gets its rim
of block ties; the left drawings are stemmed by an identity label; the free
root is tied to the first variable of every component of the code. With the
root pinned at a colour `c₀`, every component lies in the block of `c₀`, so the
rooted value is the Holant value of the palette restricted to that block
(`rootedValue_eq_holant`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement Fisher
open SymPlGH.IsingAmbient SymPlGH.MixedRootedClass PlanarHom.GraphComponentCode
open scoped Classical BigOperators

variable {A K C Bk : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} (pal : Palette A d)
variable (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
variable (drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i))
variable (tie bt : Fin b)

/-- The left templates: rim of block ties, then stems by the identity label. -/
def rootedLeftTemplate (i : Fin pal.left.length) : DrawnTemplate b (pal.left.get i).arity :=
  DrawnTemplate.stemmed (rimGraph (drawLeft i).graph) (drawLeft i).drawing.rim
    (Sum.elim (drawLeft i).kind fun _ => bt) tie

/-- The right templates: the drawings with their rims. -/
def rootedRightTemplate (i : Fin pal.right.length) : DrawnTemplate b (pal.right.get i).arity :=
  DrawnTemplate.ofDrawing (rimGraph (drawRight i).graph) (drawRight i).drawing.rim
    (Sum.elim (drawRight i).kind fun _ => bt)

/-- The gate family of the palette's left signatures. -/
abbrev rootedFamily := family (fun i => (pal.left.get i).arity) (fun i => (pal.right.get i).arity)
  (rootedLeftTemplate pal drawLeft tie bt) (rootedRightTemplate pal drawRight bt)

/-- The compiled graph of a code with the free root `0`. -/
abbrev rootedGraph (code : RawCode) : MixedCode :=
  compile (templates (rootedFamily pal drawLeft drawRight tie bt)) (rootNetwork pal.left.length bt.val code)

/-- A signature restricted to a block. -/
def restrictBlockSig (blockOf : C → Bk) (colour : Fin d → C) (β₀ : Bk) (σ : Statement.Signature A d) : Statement.Signature A d :=
  ⟨σ.arity, fun x => if ∀ p, blockOf (colour (x p)) = β₀ then σ.table x else 0⟩

/-- The palette restricted to a block. -/
def restrictBlockPal (blockOf : C → Bk) (colour : Fin d → C) (β₀ : Bk) : Palette A d :=
  ⟨pal.left.map (restrictBlockSig blockOf colour β₀), pal.right.map (restrictBlockSig blockOf colour β₀)⟩

/-- The value of one signature at a row. -/
def readRow {e : ℕ} (σ : Statement.Signature A d) (a : Fin e → Fin d) (row : Row e) : A :=
  if h : row.ports.length = σ.arity then σ.table (fun i => a (row.ports.get ⟨i.val, by omega⟩)) else 0

omit [Field K] [Fintype C] in
/-- The row value is the read of the labelled signature, or zero for an out-of-range label. -/
theorem rowValue_eq_read {e : ℕ} (side : List (Statement.Signature A d)) (a : Fin e → Fin d) (row : Row e) :
    rowValue side a row = if h : row.label < side.length then readRow (side.get ⟨row.label, h⟩) a row else 0 := by
  unfold rowValue readRow
  rfl

omit [Field K] [Fintype C] in
/-- Reading a block-restricted signature multiplies by the indicator that all ports have colours in
    the block. -/
theorem readRow_restrict (blockOf : C → Bk) (β₀ : Bk) {e : ℕ} (σ : Statement.Signature A d) (a : Fin e → Fin d)
    (row : Row e) :
    readRow (restrictBlockSig blockOf colour β₀ σ) a row =
      if ∀ p ∈ row.ports, blockOf (colour (a p)) = β₀ then readRow σ a row else 0 := by
  unfold readRow restrictBlockSig
  simp only
  by_cases h1 : row.ports.length = σ.arity
  · have equiv : (∀ p : Fin σ.arity, blockOf (colour (a (row.ports.get ⟨p.val, by omega⟩))) = β₀) ↔
        ∀ x ∈ row.ports, blockOf (colour (a x)) = β₀ := by
      constructor
      · intro h x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact h ⟨k, by omega⟩
      · intro h p
        exact h _ (List.get_mem _ _)
    simp only [h1, ↓reduceDIte, equiv]
  · simp [h1]

omit [Field K] [Fintype C] in
/-- The row value under a block-restricted palette multiplies by the indicator that all ports have
    colours in the block. -/
theorem rowValue_restrict (blockOf : C → Bk) (β₀ : Bk) {e : ℕ} (side : List (Statement.Signature A d))
    (a : Fin e → Fin d) (row : Row e) :
    rowValue (side.map (restrictBlockSig blockOf colour β₀)) a row =
      if ∀ p ∈ row.ports, blockOf (colour (a p)) = β₀ then rowValue side a row else 0 := by
  rw [rowValue_eq_read, rowValue_eq_read]
  by_cases h : row.label < side.length
  · have h' : row.label < (side.map (restrictBlockSig blockOf colour β₀)).length := by simpa using h
    have hget : (side.map (restrictBlockSig blockOf colour β₀)).get ⟨row.label, h'⟩ =
        restrictBlockSig blockOf colour β₀ (side.get ⟨row.label, h⟩) := by simp
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h), hget, readRow_restrict]
  · have h' : ¬ row.label < (side.map (restrictBlockSig blockOf colour β₀)).length := by simpa using h
    simp [h]

/-- A gate reads its template at the variables of its row. -/
theorem gateFactor_rowGate (ts : List Template) (shared : ℕ) (σ : Fin shared → C) (offset shift : ℕ) {e : ℕ}
    (row : Row e) (n : ℕ) (D : DrawnTemplate b n) (ht : gateTemplate ts (rowGate offset shift row) = D.template)
    (hv : (rowGate offset shift row).Valid ts shared) (hlen : row.ports.length = n) :
    gateFactor ts M Fin.elim0 shared σ (rowGate offset shift row) =
      templateSignature D.template M Fin.elim0
        (fun i => σ ⟨shift + (row.ports.get (Fin.cast hlen.symm i)).val, by
          have := hv.2.2 (shift + (row.ports.get (Fin.cast hlen.symm i)).val)
            (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
          exact this⟩) := by
  unfold gateFactor
  simp only [hv, ↓reduceDIte]
  refine (templateSignature_congr _ _ ht M _).trans ?_
  congr 1
  funext i
  simp only [Function.comp_apply, portsColor, rowGate]
  congr 1
  apply Fin.ext
  have hi : i.val < row.ports.length := by have := i.isLt; simp at this; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by exact hi)]
  simp only [Option.map_some, Option.getD_some, List.get_eq_getElem]
  rfl

variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.left ++ pal.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p q, blockOf (colour (x p)) ≠ blockOf (colour (x q))) → σ.table x = 0)

include hbt in
/-- The boundary value of a drawing with its rim, for a block-local value. -/
theorem rim_eval {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (kind : E → Fin b) (T : (Fin n → Fin d) → A)
    (hval : ∀ x, ι (T x) = SymPlGH.boundaryGraphValue G (fun e => M (kind e)) (fun _ => 1) (colour ∘ x))
    (hloc : ∀ x, (∃ p q, blockOf (colour (x p)) ≠ blockOf (colour (x q))) → T x = 0) (pins : Fin n → C) :
    SymPlGH.boundaryGraphValue (rimGraph G) (fun e => M (Sum.elim kind (fun _ => bt) e)) (fun _ => 1) pins =
      ι (T (colour.symm ∘ pins)) := by
  have hw : (fun e => M (Sum.elim kind (fun _ => bt) e)) =
      Sum.elim (fun e => M (kind e)) (fun _ : Fin (n - 1) => M bt) := by
    funext x; rcases x <;> rfl
  have hp : colour ∘ (colour.symm ∘ pins) = pins := by funext j; simp
  rw [hw, boundaryGraphValue_rim, hval, hp]
  by_cases h : ∃ p q, blockOf (colour ((colour.symm ∘ pins) p)) ≠ blockOf (colour ((colour.symm ∘ pins) q))
  · rw [← hp, ← hval, hloc _ h, map_zero, mul_zero]
  · push Not at h
    rw [Finset.prod_eq_one, one_mul]
    intro i _
    have := h (pathSource i) (pathTarget i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [hbt, ite_eq_left_iff]
    intro hn; exact absurd this hn

variable {pal drawLeft drawRight tie bt}

/-- The rooted template of a left row is the rooted left template of its label. -/
theorem rooted_ht_left (code : RawCode) (row : Row code.edgeCount) (hlab : row.label < pal.left.length) :
    gateTemplate (templates (rootedFamily pal drawLeft drawRight tie bt)) (rowGate 0 1 row) =
      (rootedLeftTemplate pal drawLeft tie bt ⟨row.label, hlab⟩).template := by
  have hlt : row.label < (templates (rootedFamily pal drawLeft drawRight tie bt)).length := by
    simp [templates]; omega
  simp only [gateTemplate, rowGate, zero_add]
  rw [List.getD_eq_getElem _ _ hlt]
  exact templates_left _ _ ⟨row.label, hlab⟩ hlt

/-- The rooted template of a right row is the rooted right template of its label. -/
theorem rooted_ht_right (code : RawCode) (row : Row code.edgeCount) (hlab : row.label < pal.right.length) :
    gateTemplate (templates (rootedFamily pal drawLeft drawRight tie bt)) (rowGate pal.left.length 1 row) =
      (rootedRightTemplate pal drawRight bt ⟨row.label, hlab⟩).template := by
  have hlt : pal.left.length + row.label < (templates (rootedFamily pal drawLeft drawRight tie bt)).length := by
    simp [templates]; omega
  simp only [gateTemplate, rowGate]
  rw [List.getD_eq_getElem _ _ hlt]
  exact templates_right _ _ ⟨row.label, hlab⟩ hlt

include hbt blockLocal in
/-- In the rooted network, the gate factor of a left row is its left row value. -/
theorem rooted_left_gateFactor (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (hv : (rowGate 0 1 row).Valid (templates (rootedFamily pal drawLeft drawRight tie bt)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 1 + x.val < shared) :
    gateFactor (templates (rootedFamily pal drawLeft drawRight tie bt)) M Fin.elim0 shared σ (rowGate 0 1 row) =
      ι (rowValue pal.left (fun x => colour.symm (σ ⟨1 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.1 row hrow
  let i : Fin pal.left.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ 0 1 row _ _ (rooted_ht_left code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_stemmed _ _ _ _ M tieId _).trans ?_
  refine (rim_eval bt blockOf hbt (drawLeft i).graph (drawLeft i).kind (pal.left.get i).table (drawLeft i).value
    (blockLocal _ (List.mem_append_left _ (List.get_mem _ _))) _).trans ?_
  rw [rowValue_eq pal.left _ row hlab hlen]
  rfl

include hbt blockLocal in
/-- In the rooted network, the gate factor of a right row is its right row value. -/
theorem rooted_right_gateFactor (code : RawCode) (well : code.WellFormed pal)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.right)
    (hv : (rowGate pal.left.length 1 row).Valid (templates (rootedFamily pal drawLeft drawRight tie bt)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 1 + x.val < shared) :
    gateFactor (templates (rootedFamily pal drawLeft drawRight tie bt)) M Fin.elim0 shared σ
        (rowGate pal.left.length 1 row) =
      ι (rowValue pal.right (fun x => colour.symm (σ ⟨1 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.2.1 row hrow
  let i : Fin pal.right.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ _ 1 row _ _ (rooted_ht_right code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_ofDrawing _ _ _ M _).trans ?_
  refine (rim_eval bt blockOf hbt (drawRight i).graph (drawRight i).kind (pal.right.get i).table (drawRight i).value
    (blockLocal _ (List.mem_append_right _ (List.get_mem _ _))) _).trans ?_
  rw [rowValue_eq pal.right _ row hlab hlen]
  rfl

/-! ### The block of a component -/

section Core

variable (code : RawCode) (well : code.WellFormed pal) (x : Fin code.edgeCount → Fin d)

/-- The edges of a row carry one block. -/
def RowUniform (row : Row code.edgeCount) : Prop :=
  ∀ p ∈ row.ports, ∀ q ∈ row.ports, blockOf (colour (x p)) = blockOf (colour (x q))

include blockLocal well in
/-- A row with nonzero restricted value is uniform on the block. -/
theorem rowUniform_of_ne (side : Bool) (row : Row code.edgeCount)
    (hrow : row ∈ (if side then code.right else code.left))
    (hne : rowValue (if side then pal.right else pal.left) x row ≠ 0) : RowUniform (colour := colour) blockOf code x row := by
  intro p hp q hq
  by_contra hpq
  apply hne
  have valid : row.Valid (if side then pal.right else pal.left) := by
    cases side
    · exact well.1 row hrow
    · exact well.2.1 row hrow
  obtain ⟨hlab, hlen⟩ := valid
  rw [rowValue_eq _ _ row hlab hlen]
  apply blockLocal
  · cases side
    · exact List.mem_append_left _ (List.get_mem _ _)
    · exact List.mem_append_right _ (List.get_mem _ _)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, by simpa using hpq⟩

/-- Edges of one part carry one block when every row does. -/
theorem part_block (hall : ∀ row ∈ code.left ++ code.right, RowUniform (colour := colour) blockOf code x row)
    (u v : Fin code.edgeCount) (h : Together (parts (variableGraph code)) u.val v.val) :
    blockOf (colour (x u)) = blockOf (colour (x v)) := by
  have reach := together_reach (variableGraph code) h
  let f : ℕ → Option Bk := fun n => if hn : n < code.edgeCount then some (blockOf (colour (x ⟨n, hn⟩))) else none
  suffices key : ∀ n, Reach (variableGraph code).edges u.val n → f u.val = f n by
    simpa [f] using key v.val reach
  intro n reach
  induction reach with
  | refl => rfl
  | tail _ step ih =>
    rw [ih]
    obtain ⟨_, e, he, hst⟩ := step
    simp only [variableGraph, List.mem_flatMap, List.mem_map] at he
    obtain ⟨row, hrow, pr, hpr, rfl⟩ := he
    have hp1 : pr.1 ∈ row.ports := (List.of_mem_zip hpr).1
    have hp2 : pr.2 ∈ row.ports := List.mem_of_mem_tail (List.of_mem_zip hpr).2
    have uni := hall row hrow pr.1 hp1 pr.2 hp2
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; subst h2; simp [f, uni]
    · simp only at h1 h2; subst h1; subst h2; simp [f, uni]

include blockLocal well in
/-- **The block selection by the root ties.** -/
theorem rooted_core (c₀ : C) (tf : List ℕ → K)
    (htf : ∀ part ∈ parts (variableGraph code), ∀ e : Fin code.edgeCount, e.val = part.headD 0 →
      tf part = if blockOf (colour (x e)) = blockOf c₀ then 1 else 0) :
    ((parts (variableGraph code)).map tf).prod *
        ι ((code.left.map (rowValue pal.left x)).prod * (code.right.map (rowValue pal.right x)).prod) =
      ι ((code.left.map (rowValue (pal.left.map (restrictBlockSig blockOf colour (blockOf c₀))) x)).prod *
        (code.right.map (rowValue (pal.right.map (restrictBlockSig blockOf colour (blockOf c₀))) x)).prod) := by
  have hmap : ∀ (side : List (Statement.Signature A d)) (rows : List (Row code.edgeCount)),
      rows.map (rowValue (side.map (restrictBlockSig blockOf colour (blockOf c₀))) x) =
        rows.map fun row => if ∀ p ∈ row.ports, blockOf (colour (x p)) = blockOf c₀ then rowValue side x row else 0 :=
    fun side rows => List.map_congr_left fun row _ => rowValue_restrict blockOf _ side x row
  rw [hmap, hmap]
  by_cases good : ∀ e : Fin code.edgeCount, blockOf (colour (x e)) = blockOf c₀
  · have hone : ((parts (variableGraph code)).map tf).prod = 1 := by
      apply List.prod_eq_one
      intro t ht
      obtain ⟨part, hp, rfl⟩ := List.mem_map.mp ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [htf _ hp ⟨_, head_lt code ⟨j, hj⟩⟩ rfl]
      simp [good]
    rw [hone, one_mul]
    congr 3 <;> (apply List.map_congr_left; intro row _; simp [good])
  · push Not at good
    obtain ⟨e0, he0⟩ := good
    -- the right side vanishes at the left row of `e0`
    have hmem : e0 ∈ sidePorts code.left := List.count_pos_iff.mp (by rw [well.2.2.1 e0]; omega)
    obtain ⟨row0, hrow0, he0row⟩ := List.mem_flatMap.mp hmem
    have rhs0 : (code.left.map fun row =>
        if ∀ p ∈ row.ports, blockOf (colour (x p)) = blockOf c₀ then rowValue pal.left x row else 0).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨row0, hrow0, by
        have hn : ¬ (∀ p ∈ row0.ports, blockOf (colour (x p)) = blockOf c₀) := fun h => he0 (h e0 he0row)
        simp only [hn, ↓reduceIte]⟩)
    rw [rhs0, zero_mul, map_zero]
    by_cases hz : (code.left.map (rowValue pal.left x)).prod * (code.right.map (rowValue pal.right x)).prod = 0
    · rw [hz, map_zero, mul_zero]
    · have hl : ∀ row ∈ code.left, rowValue pal.left x row ≠ 0 := fun row hr h0 =>
        hz (by rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, hr, h0⟩), zero_mul])
      have hr : ∀ row ∈ code.right, rowValue pal.right x row ≠ 0 := fun row hr' h0 =>
        hz (by rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, hr', h0⟩), mul_zero])
      have hall : ∀ row ∈ code.left ++ code.right, RowUniform (colour := colour) blockOf code x row := by
        intro row hrow
        rcases List.mem_append.mp hrow with h | h
        · exact rowUniform_of_ne (blockLocal := blockLocal) (well := well) (side := false) (row := row)
            (hrow := h) (hne := hl row h)
        · exact rowUniform_of_ne (blockLocal := blockLocal) (well := well) (side := true) (row := row)
            (hrow := h) (hne := hr row h)
      obtain ⟨part, hpart, he0p⟩ := vertex_mem_part (variableGraph code) e0.val e0.isLt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
      let h0 : Fin code.edgeCount := ⟨_, head_lt code ⟨j, hj⟩⟩
      have same := part_block (hall := hall) (u := h0) (v := e0) (h := ⟨_, hpart, head_mem_part code ⟨j, hj⟩, he0p⟩)
      have hzero : ((parts (variableGraph code)).map tf).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨_, hpart, by
          rw [htf _ hpart h0 rfl]
          have hn : ¬ blockOf (colour (x h0)) = blockOf c₀ := by rw [same]; exact he0
          simp only [hn, ↓reduceIte]⟩)
      rw [hzero, zero_mul]

include hbt blockLocal in
/-- **The rooted value identity**: with the root pinned at `c₀`, the compiled
graph has the Holant value of the palette restricted to the block of `c₀`. -/
theorem rootedValue_eq_holant (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1) (c₀ : C) :
    rootedClassValue M id c₀ (0, rootedGraph pal drawLeft drawRight tie bt code) =
      ι (holant (restrictBlockPal pal blockOf colour (blockOf c₀)) code) := by
  let T := rootedFamily pal drawLeft drawRight tie bt
  let w := rootNetwork pal.left.length bt.val code
  have valid : w.Valid (templates T) b 0 :=
    network_valid _ _ 1 (rootEdges bt.val code) code (fits_of_wellFormed pal code well)
      (rootEdges_valid code bt.val bt.isLt)
  have htsV : ∀ t ∈ templates T, t.code.Valid b 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact ofColoredFinGraph_valid _ _
  have htsU : ∀ t ∈ templates T, t.unaries = [] := by
    intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  have hV : 0 < (compile (templates T) w).vertices := by rw [compile_vertices]; simp [network]
  have hV' : (0, rootedGraph pal drawLeft drawRight tie bt code).1 <
      (0, rootedGraph pal drawLeft drawRight tie bt code).2.vertices := hV
  unfold rootedClassValue
  rw [dite_eq_left_of_eq_true (eq_true hV')]
  unfold MixedRootedClass.atRoot
  simp only [id]
  rw [sum_pinned_compile (templates T) htsV htsU M w.base w.gates valid.1 valid.2.2 0 (by simp [w, network]) c₀]
  rw [← Finset.sum_filter]
  unfold holant
  rw [map_sum]
  have hsh : ∀ e : Fin code.edgeCount, 1 + e.val < w.base.vertices := fun e => by
    show 1 + e.val < 1 + code.edgeCount; omega
  let ext : (Fin code.edgeCount → Fin d) → Fin w.base.vertices → C := fun x v =>
    if h : v.val = 0 then c₀ else colour (x ⟨v.val - 1, by have := v.isLt; simp [w, network] at this; omega⟩)
  refine Finset.sum_nbij' (fun σ e => colour.symm (σ ⟨1 + e.val, hsh e⟩)) ext
    (fun _ _ => Finset.mem_univ _) (fun x _ => by simp [ext]) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    funext v
    by_cases hv : v.val = 0
    · simp only [ext, hv, ↓reduceDIte]
      rw [← hσ]; congr 1; exact (Fin.ext hv).symm
    · simp only [ext, hv, ↓reduceDIte, Equiv.apply_symm_apply]
      congr 1; apply Fin.ext; simp; omega
  · intro x _
    funext e
    simp [ext]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let x : Fin code.edgeCount → Fin d := fun e => colour.symm (σ ⟨1 + e.val, hsh e⟩)
    change binaryWeight w.base M σ * (w.gates.map (gateFactor (templates T) M Fin.elim0 w.base.vertices σ)).prod =
      ι ((code.left.map (rowValue (pal.left.map (restrictBlockSig blockOf colour (blockOf c₀))) x)).prod *
        (code.right.map (rowValue (pal.right.map (restrictBlockSig blockOf colour (blockOf c₀))) x)).prod)
    rw [← rooted_core (blockLocal := blockLocal) (well := well) (x := x) (c₀ := c₀)
      (tf := fun part => MixedCode.binaryValue w.base.vertices b M σ (0, 1 + part.headD 0, bt.val))]
    · congr 1
      · simp [binaryWeight, w, network, rootEdgesBy, List.map_map, Function.comp_def]
      · simp only [w, network, List.map_append, List.map_map, List.prod_append, map_mul, map_list_prod]
        congr 1
        · congr 1
          apply List.map_congr_left
          intro row hrow
          exact rooted_left_gateFactor (pal := pal) blockOf hbt blockLocal code well tieId _ σ row hrow
            (valid.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh
        · congr 1
          apply List.map_congr_left
          intro row hrow
          exact rooted_right_gateFactor (pal := pal) blockOf hbt blockLocal code well _ σ row hrow
            (valid.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh
    · intro part hpart e he
      have hlt : 1 + part.headD 0 < w.base.vertices := by rw [← he]; exact hsh e
      simp only [MixedCode.binaryValue]
      rw [dite_eq_left_of_eq_true (eq_true ⟨by simp [w, network], hlt, bt.isLt⟩), hbt]
      have h0 : σ ⟨0, by simp [w, network]⟩ = c₀ := hσ
      have h1 : colour (x e) = σ ⟨1 + part.headD 0, hlt⟩ := by
        simp only [x, Equiv.apply_symm_apply]; congr 1; exact Fin.ext (by simp [he])
      rw [h0, h1, eq_comm (a := blockOf c₀)]

end Core

end SymPlGH.HolantNetwork
