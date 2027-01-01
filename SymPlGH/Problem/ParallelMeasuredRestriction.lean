module

public import SymPlGH.Problem.ParallelMeasuredEuler
public import SymPlGH.Problem.Cyclic.CyclicRowsOfTriples
public import SymPlGH.Source.FinRotateFirstReturn
public import PlanarHom.IncidenceEmbedding
public import Mathlib.Data.Finset.Sort

/-!
# Restrict the coherent parallel drawing to the original wires

The same central occurrence of each edge is used at both endpoints.
Reading the original ports from this subset of the forward expanded
rows preserves their measured cyclic order and the straight germs.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization ParallelSource CirclePoleChart
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour
open scoped Classical

private theorem finite_height_rank {n : ℕ} (value : Fin n → ℝ) (injective : Function.Injective value) :
    ∃ (rank : Fin n ≃ Fin n) (sorted : Fin n → ℝ), StrictMono sorted ∧ ∀ i, sorted (rank i) = value i := by
  let S : Finset ℝ := Finset.univ.image value
  have card : S.card = n := by
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  let put : Fin n ≃ S := Equiv.ofBijective (fun i => ⟨value i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun i j same => injective (congrArg Subtype.val same),by
      rintro ⟨y,found⟩
      obtain ⟨i,_,same⟩ := Finset.mem_image.mp found
      exact ⟨i,Subtype.ext same⟩⟩
  let order := S.orderIsoOfFin card
  let rank := put.trans order.toEquiv.symm
  exact ⟨rank,fun i => (order i).val,order.strictMono,
    fun i => congrArg Subtype.val (order.apply_symm_apply (put i))⟩

private theorem ofFn_rotation {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n) :
    (List.ofFn e).formPerm (e i) = e (finRotate n i) := by
  let row := List.ofFn e
  have distinct : row.Nodup := List.nodup_ofFn.mpr e.injective
  let j : Fin row.length := ⟨i.val, List.length_ofFn.symm ▸ i.isLt⟩
  have value : row.get j = e i := by simp [row,j]
  have rotateValue {p : ℕ} (x : Fin p) : (finRotate p x).val = (x.val+1)%p := by
    have h := finRotate_pow_value x 1
    rwa [pow_one] at h
  have next : row.formPerm (row.get j) = row.get (finRotate row.length j) :=
    (List.formPerm_apply_getElem row distinct j.val j.isLt).trans
      (congrArg row.get (Fin.ext (rotateValue j).symm))
  rw [value] at next
  rw [next]
  change (List.ofFn e)[(finRotate row.length j).val] = _
  rw [List.getElem_ofFn]
  apply congrArg e
  apply Fin.ext
  change (finRotate row.length j).val = (finRotate n i).val
  rw [rotateValue,rotateValue]
  have sameLength : row.length = n := List.length_ofFn
  have sameIndex : j.val = i.val := rfl
  rw [sameIndex,sameLength]

private theorem measuredRank_forward {n : ℕ} (height : Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (sorted : Fin n → ℝ) (strict : StrictMono sorted) (reads : ∀ i, sorted (rank i) = height i)
    (triples : ∀ a b c : Fin n, CyclicHeightOrder (height a) (height b) (height c) ↔ CyclicPortBetween a c b) :
    Function.Semiconj rank (finRotate n) (finRotate n) := by
  have first : StrictMono ((fun i : Fin n => (i.val : ℝ)) ∘ Equiv.refl (Fin n)) := by
    intro a b before
    change (a.val : ℝ) < b.val
    exact_mod_cast (show a.val < b.val from before)
  have second : StrictMono (height ∘ rank.symm) := by
    intro a b before
    change height (rank.symm a) < height (rank.symm b)
    rw [← reads (rank.symm a),← reads (rank.symm b),rank.apply_symm_apply,rank.apply_symm_apply]
    exact strict before
  have order (a b c : Fin n) : CyclicHeightOrder (a.val : ℝ) b.val c.val ↔ CyclicHeightOrder (height a) (height
      b) (height c) := by
    rw [triples]
    unfold CyclicHeightOrder CyclicPortBetween
    simp only [Nat.cast_lt]
    omega
  have rotated := ofFn_isRotated_of_cyclicTriples (Equiv.refl (Fin n)) rank.symm _ height first second order
  have same := List.formPerm_eq_of_isRotated (List.nodup_ofFn.mpr (Equiv.refl (Fin n)).injective) rotated
  intro i
  apply rank.symm.injective
  rw [rank.symm_apply_apply]
  calc
    finRotate n i = (List.ofFn (Equiv.refl (Fin n))).formPerm i := (ofFn_rotation (Equiv.refl (Fin n)) i).symm
    _ = (List.ofFn rank.symm).formPerm (rank.symm (rank i)) := by rw [← same,rank.symm_apply_apply]
    _ = _ := ofFn_rotation rank.symm (rank i)

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

/-- Distinct measured heights with the printed cyclic triple order
give the forward rank of the same literal row. -/
theorem exists_forwardMeasuredRotationRow (h : Dart E → ℝ) (v : V)
    (distinct : Function.Injective (fun i : Fin (R.row v).length => h ((R.row v).get i)))
    (cyclic : ∀ i j k : Fin (R.row v).length,
      CyclicHeightOrder (h ((R.row v).get i)) (h ((R.row v).get j)) (h ((R.row v).get k)) ↔
        CyclicPortBetween i k j) :
    ∃ row : MeasuredRotationRow R h v, row.Forward := by
  obtain ⟨rank,sorted,ordered,fits⟩ := finite_height_rank _ distinct
  let forward := measuredRank_forward _ rank sorted ordered fits cyclic
  exact ⟨⟨rank,sorted,ordered,fits,Or.inl forward⟩,forward⟩

variable (D : MeasuredPlaneDrawing (ParallelSource.rows R 3))

private def middleCopy (a : Dart E) : Dart (E × Fin 3) := ((a.1,1),a.2)

omit [DecidableEq (Dart E)] in
private theorem middleCopy_eq (a : Dart E) : middleCopy a = copyDart a (1 : Fin 3) := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

private def middleEmbedding : IncidenceEmbedding G (G.thicken 3) where
  vertex := (Equiv.refl V).toEmbedding
  edge := ⟨fun e => (e,(1 : Fin 3)),fun _ _ same => congrArg Prod.fst same⟩
  src_eq _ := rfl
  dst_eq _ := rfl

private def middlePosition (v : V) (i : Fin (R.row v).length) :
    Fin ((ParallelSource.rows R 3).row v).length :=
  ⟨i.val*3+1,by rw [row_length]; have := i.isLt; omega⟩

private theorem middlePosition_read (v : V) (i : Fin (R.row v).length) :
    ((ParallelSource.rows R 3).row v).get (middlePosition R v i) = middleCopy ((R.row v).get i) := by
  rw [middleCopy_eq]
  exact expand_get (R.row v) i (1 : Fin 3)

private theorem middleRow_forward (v : V) (forward : (D.row v).Forward) :
    ∃ row : MeasuredRotationRow R (D.dartHeight ∘ middleCopy) v, row.Forward := by
  let measure (i : Fin (R.row v).length) := D.dartHeight (middleCopy ((R.row v).get i))
  have read (i : Fin (R.row v).length) :
      (D.row v).sorted ((D.row v).rank (middlePosition R v i)) = measure i := by
    rw [(D.row v).reads,middlePosition_read]
  have distinct : Function.Injective measure := by
    intro i j same
    have step : middlePosition R v i = middlePosition R v j :=
      (D.row v).rank.injective ((D.row v).increasing.injective ((read i).trans (same.trans (read j).symm)))
    apply Fin.ext
    have n := congrArg Fin.val step
    change i.val*3+1 = j.val*3+1 at n
    omega
  have triple (a b c : Fin (R.row v).length) :
      CyclicHeightOrder (measure a) (measure b) (measure c) ↔ CyclicPortBetween a c b := by
    rw [← read a,← read b,← read c,cyclicHeightOrder_rank_forward (D.row v).rank forward _ (D.row v).increasing]
    unfold CyclicPortBetween
    dsimp only [middlePosition]
    omega
  exact exists_forwardMeasuredRotationRow R _ v distinct triple

/-- The same measured middle occurrence at both ends gives a
forward drawing of the exact original graph and its named rows. -/
theorem exists_forward_middleMeasuredDrawing (forward : ∀ v, (D.row v).Forward) :
    ∃ E₀ : MeasuredPlaneDrawing R, ∀ v, (E₀.row v).Forward := by
  choose measured direct using fun v => middleRow_forward R D v (forward v)
  let old : MeasuredPlaneDrawing R :=
    { drawing := D.drawing.pullback middleEmbedding
      ray := D.ray ∘ middleCopy
      pole := D.pole
      unit := fun a => D.unit (middleCopy a)
      away := fun a => by
        rcases a with ⟨e,b⟩
        cases b <;> exact D.away _
      germ := fun a => by
        rcases a with ⟨e,b⟩
        cases b
        · exact D.germ ((e,1),false)
        · exact D.germ ((e,1),true)
      poleCircle := D.poleCircle
      row := fun v => measured v }
  exact ⟨old,direct⟩

variable [Fintype V] [Fintype E]

/-- A connected loopless planar rotation on incident vertices admits
a measured drawing with the specified forward order at every vertex. -/
theorem exists_forwardMeasuredDrawing_of_connected_nonloop
    (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (plane : (rotationSystem R).planarEulerMeasure = 0)
    (nonloop : ∀ e, G.src e ≠ G.dst e)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ M : MeasuredPlaneDrawing R, ∀ v, (M.row v).Forward := by
  obtain ⟨thick,forward⟩ := exists_forwardParallel_of_plane R incident plane nonloop connected
  exact exists_forward_middleMeasuredDrawing R thick forward

end SymPlGH.Bridge.RotationWheel
