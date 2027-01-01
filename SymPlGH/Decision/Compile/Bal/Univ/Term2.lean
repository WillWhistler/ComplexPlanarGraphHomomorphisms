module

public import SymPlGH.Decision.Compile.Bal.Univ.Term

/-!
# Some prefix of the enumeration is a spanning prefix

Lemma 43.1: the search terminates uniformly in the tuples (see `Univ/Term.lean`).
`exists_prefixOK`: for typed generators containing both cups and all flips, some prefix of the
enumeration of all diagram expressions is a spanning prefix at the words `X → Y`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix Finset
open scoped Matrix Kronecker

variable {gs : GenL}

/-- A matrix boxed at `r × c` is boxed at every larger box. -/
theorem Boxed.weaken {r c r' c' : ℕ} {A : FM} (h : Boxed r c A) (hr : r ≤ r') (hc : c ≤ c') :
    Boxed r' c' A := fun i j hij => h i j fun h' => hij ⟨by omega, by omega⟩

/-- The ordinary tables are flat matrices of the sizes of the words. -/
theorem otab_boxed (hok : GsOK gs) {n : ℕ} {T : ℕ → FM} (hT : TBoxed n gs T) :
    ∀ g < gs.length, Boxed (sz n (gtgt gs g)) (sz n (gsrc gs g)) (otab n gs T g) := by
  intro g hg
  by_cases h0 : gkind gs g = 0
  · simp only [otab, gval, h0]; exact hT g hg h0
  · have e1 : otab n gs T g = otab n gs (flatR (tOf (n := n) (gs := gs) T)) g := by
      simp only [otab, gval]
      split
      · next h => exact absurd h h0
      all_goals rfl
    rw [e1, otab_eq_vtab hok _ g hg]
    obtain ⟨d, hd, h1, h2⟩ := hok g hg
    simp only [vtab, hd]
    rw [← h1, ← h2]
    exact boxed_matFM _

/-- If the generator tables are boxed at the generator sizes, the presentation values are boxed at
    the sizes of the words. -/
theorem pv_boxed {n : ℕ} {V : ℕ → FM}
    (hV : ∀ g < gs.length, Boxed (sz n (gtgt gs g)) (sz n (gsrc gs g)) (V g)) (l : List ℕ) (X Y : Word Bool) :
    Boxed (sz n Y) (sz n X) (pv n gs V l X Y) := by
  unfold pv
  rcases hd : (decT l).bind (ov n gs V) with _ | ⟨X', Y', F⟩
  · exact fun _ _ _ => rfl
  · simp only
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rcases hl : decT l with _ | u
      · rw [hl] at hd; simp at hd
      · rw [hl, Option.bind_some] at hd
        exact ov_boxed hV u hd
    · exact fun _ _ _ => rfl

/-- The presentation values depend only on the tables at the listed generators. -/
theorem pvG_congr {R : Type*} [CommRing R] (cj : R → R) (n : ℕ) {V V' : ℕ → ℕ → ℕ → R}
    (h : ∀ g < gs.length, V g = V' g) (l : List ℕ) (X Y : Word Bool) :
    pvG cj n gs V l X Y = pvG cj n gs V' l X Y := by
  unfold pvG
  rcases decT l with _ | u
  · rfl
  · simp only [Option.bind_some, ovG_congr cj n gs h u]

variable {p k : ℕ} {X Y : Word Bool}

/-- **The specialization of the polynomial vectors** at the real coordinates of a reading. -/
theorem eval_fv {q : Seq p k} (T : Fin q.1 → ℕ → FM)
    (hT : ∀ i, ∀ g < gs.length, gkind gs g = 0 → Boxed (bnd p gs X Y) (bnd p gs X Y) (T i g))
    (j : ℕ) (e : Ent p k gs X Y q) :
    MvPolynomial.eval (pt T) (fv p k gs X Y q j e) =
      pv (q.2 e.1 : ℕ) gs (otab (q.2 e.1 : ℕ) gs (T e.1)) (tok j) X Y e.2.1 e.2.2 := by
  unfold fv
  have h1 := congrFun (congrFun (pvG_map (MvPolynomial.eval (pt T)) (eval_cjP T) (q.2 e.1 : ℕ) gs
    (fun g => gval (q.2 e.1 : ℕ) (PT p k gs X Y q e.1) (gkind gs g) g) (tok j) X Y) e.2.1) e.2.2
  simp only [gmap] at h1
  rw [← h1, pv_eq_pvG]
  refine congrFun (congrFun (pvG_congr _ _ (fun g hg => ?_) _ _ _) _) _
  show gmap (MvPolynomial.eval (pt T)) (gval _ (PT p k gs X Y q e.1) (gkind gs g) g) = _
  rw [gmap_gval]
  simp only [otab, gval]
  split
  · next h0 => exact gmap_PT T e.1 hg (hT e.1 g hg h0)
  all_goals rfl

/-- Entry `l` of the prefix of length `N` is token list `l`. -/
theorem pre_getElem {N : ℕ} (l : Fin (pre N).length) : (pre N)[l] = tok l := by
  have h : (l : ℕ) < (List.range N).length := by simpa [pre] using l.isLt
  calc (pre N)[l] = ((List.range N).map tok)[(l : ℕ)]'(by simpa using h) := rfl
    _ = tok ((List.range N)[(l : ℕ)]'h) := List.getElem_map ..
    _ = tok l := by rw [List.getElem_range]

/-- The flat entries of a family of matrices between two words. -/
def entL {a : ℕ} (ns : Fin a → ℕ) (B : ℕ) (X Y : Word Bool) :
    (∀ i, Word.Mat (fun _ : Bool => ns i) X Y) →ₗ[ℂ] (Fin a × Fin B × Fin B → ℂ) where
  toFun W e := matFM (W e.1) e.2.1 e.2.2
  map_add' W W' := by funext e; simp [matFM_add]
  map_smul' c W := by funext e; simp [matFM_smul]

variable (p k) in
/-- **Some prefix of the enumeration is a spanning prefix** (Lemma 43.1, termination). -/
theorem exists_prefixOK (hok : GsOK gs) (hs : HasStd gs) (X Y : Word Bool) :
    ∃ N, PrefixOK p k gs (pre N) X Y := by
  obtain ⟨N, hN⟩ := exists_prefix_fv p k gs X Y
  refine ⟨N, ?_⟩
  intro a ha ns hns T hT w hw hc
  let B := bnd p gs X Y
  let q : Seq p k := ⟨⟨a, by omega⟩, fun i => ⟨ns i, by have := hns i; omega⟩⟩
  have hTB : ∀ i, ∀ g < gs.length, gkind gs g = 0 → Boxed B B (T i g) := by
    intro i g hg h0
    have hb := sz_le_bnd_gen p gs X Y (hns i) hg
    exact Boxed.weaken (hT i g hg h0) hb.1.le hb.2.le
  let φ : PR p k gs X Y q →+* ℂ := MvPolynomial.eval (pt (q := q) T)
  have spec : ∀ j (e : Ent p k gs X Y q), φ (fv p k gs X Y q j e) =
      pv (ns e.1) gs (otab (ns e.1) gs (T e.1)) (tok j) X Y e.2.1 e.2.2 :=
    fun j e => eval_fv (q := q) T hTB j e
  -- the compatible family lies in the joint span
  let t : ∀ i, Reading (GG gs) (ns i) := fun i => tOf (T i)
  let W : ∀ i, Word.Mat (fun _ : Bool => ns i) X Y := fun i => ufl (w i)
  have hW : (fun i => matFM (W i)) = w := funext fun i => matFM_ufl (hw i)
  have hc' : FCompat ns gs (fun i => flatR (t i)) X Y (fun i => matFM (W i)) := by
    rw [hW]
    exact hc.congr_T fun i g hg h0 => (flatR_tOf (hT i) g hg h0).symm
  have hJ : JointCompatible ns t W := (fcompat_iff_jointCompatible ns t W).1 hc'
  have hmem : W ∈ jointSpan ns t X Y :=
    (mem_jointSpan_iff SymPlGH.Tensor.Symmetry.unitaryComparisonStatement
      SymPlGH.Tensor.Symmetry.fixedTensorsStatement W).2 hJ
  -- every diagram family is the specialization of some polynomial vector
  let gv : ℕ → (Ent p k gs X Y q → ℂ) := fun j e => φ (fv p k gs X Y q j e)
  have hdiag : ∀ D : Diagram (Std (GG gs)) X Y,
      entL ns B X Y (fun i => (reading (Std (GG gs)) (stdRead (ns i) (t i))).read' D) ∈
        Submodule.span ℂ (Set.range gv) := by
    intro D
    refine Submodule.subset_span ⟨Encodable.encode (encT (encD hs D)), ?_⟩
    funext e
    show φ (fv p k gs X Y q _ e) = matFM _ e.2.1 e.2.2
    rw [spec, tok_encode]
    obtain ⟨D', hD', eD'⟩ := exists_encD hs (t e.1) D
    have hov : ov (ns e.1) gs (otab (ns e.1) gs (T e.1)) (encD hs D) =
        some (X, Y, matFM ((reading (Std (GG gs)) (stdRead (ns e.1) (t e.1))).read' D)) := by
      have h1 : ov (ns e.1) gs (otab (ns e.1) gs (T e.1)) (encD hs D) =
          ov (ns e.1) gs (otab (ns e.1) gs (flatR (t e.1))) (encD hs D) :=
        ovG_congr _ _ _ (fun g hg => by
          simp only [otab, gval]
          split
          · next h0 => exact (flatR_tOf (hT e.1) g hg h0).symm
          all_goals rfl) _
      rw [h1, ov_otab hok (t e.1) (encD hs D), hD']
      simp only [Option.map_some, dval, eD']
    simp only [pv, decT_encT, Option.bind_some, hov, and_self, ite_true]
  have hmem' : (fun e : Ent p k gs X Y q => w e.1 e.2.1 e.2.2) ∈ Submodule.span ℂ (Set.range gv) := by
    have : entL ns B X Y W = fun e : Ent p k gs X Y q => w e.1 e.2.1 e.2.2 := by
      funext e; show matFM (W e.1) e.2.1 e.2.2 = _; rw [matFM_ufl (hw e.1)]
    rw [← this]
    have hle : (jointSpan ns t X Y).map (entL ns B X Y) ≤ Submodule.span ℂ (Set.range gv) := by
      rw [jointSpan, Submodule.map_span_le]
      rintro _ ⟨D, rfl⟩
      exact hdiag D
    exact hle ⟨W, hmem, rfl⟩
  have hpre : Submodule.span ℂ (Set.range gv) ≤
      Submodule.span ℂ (Set.range fun l : Fin N => gv l) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := hN q φ j
    have himg : ((fun j' e => φ (fv p k gs X Y q j' e)) '' Set.Iio N) = Set.range fun l : Fin N => gv l := by
      ext v
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
      exact ⟨fun ⟨j', hj', h⟩ => ⟨⟨j', hj'⟩, h⟩, fun ⟨l, h⟩ => ⟨l, l.isLt, h⟩⟩
    rw [himg] at this
    exact this
  obtain ⟨c, hcsum⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hpre hmem')
  have hlen : (pre N).length = N := by simp [pre]
  refine ⟨fun l => c (Fin.cast hlen l), fun i => ?_⟩
  have hpb : ∀ l : Fin (pre N).length, Boxed (sz (ns i) Y) (sz (ns i) X)
      (pv (ns i) gs (otab (ns i) gs (T i)) (pre N)[l] X Y) :=
    fun l => pv_boxed (otab_boxed hok (hT i)) _ X Y
  refine Boxed.ext (hw i) (Boxed.sum _ fun l _ => (hpb l).smul _) fun r hr col hcol => ?_
  have hrB : r < B := lt_of_lt_of_le hr (sz_le_bnd_Y p gs X Y (hns i)).le
  have hcB : col < B := lt_of_lt_of_le hcol (sz_le_bnd_X p gs X Y (hns i)).le
  have e := congrFun hcsum (i, ⟨r, hrB⟩, ⟨col, hcB⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← (Fin.castOrderIso hlen).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [gv, spec]
  congr 2
  rw [pre_getElem]
  rfl

end SymPlGH.Decision.Compile.Bal.Univ
