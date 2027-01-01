module

public import SymPlGH.Decision.Even.Open.SeedValue

/-!
# The value of the seed state

Lemma 14.21 (the entrance at a fixed colouring: the colour is copied along the stem, and each `R → L` edge
receives `H_{xy}^2` from `E`; the host traces multiply the inner products of consecutive rank-one vectors
around the black walks, which gives `q^{-|E(G)|/2}` times `H_{xy}` on `L → R` and `\overline{H_{xy}}` on
`R → L`, counted once per edge; since `H_{xy}^2 \overline{H_{xy}} = H_{xy}`, this is the required value up to
the stated global scalar at every assignment of the marks).

The black corners after the root corners read the colours of their roots (the indicators of the chains), so the sum
over the colours of the black corners is a sum over the colourings of the vertices (`sumVars_force`,
`sumVars_vertices`). At a colouring `x` the host traces are the inner products of consecutive corners around the black
faces, one factor for every black dart; the pairs are the black darts of `R`, each with its incidence sum
`c_E H_{xy}^2` up to the gauges; the gauges cancel at every vertex, the grade of its coupon being its half-degree
modulo the period; and `H_{xy}^2 \overline{H_{xy}} = H_{xy}`. The value of the seed state at the colours `m₁, m₂` of its
marks is the constant of the seed times the sum over the colourings of the vertices with the ports at `m₁, m₂` of the
fields of the coupons and of `H` on every black dart, read from its end of `L` to its end of `R`
(`SeedMap.value_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

/-! ### Sums over names forced to other names -/

/-- **A sum over names forced to the colours of other names**: summed over the names `ns`, each forced by an indicator
to the colour of a name `f n` outside the list, an integrand is read at the assignment that puts every name of `ns` at
the colour of its image. -/
theorem sumVars_force (range : ℕ → ℕ) (f : ℕ → ℕ) :
    ∀ (ns : List ℕ), ns.Nodup → (∀ n ∈ ns, f n ∉ ns) → ∀ (G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      (∀ n ∈ ns, base (f n) < range n) →
      sumVars range ns (fun κ => (ns.map fun n => if κ n = κ (f n) then (1 : ℂ) else 0).prod * G κ) base =
        G (fun k => if k ∈ ns then base (f k) else base k)
  | [], _, _, G, base, _ => by
      simp only [sumVars, List.map_nil, List.prod_nil, one_mul, List.not_mem_nil, ↓reduceIte]
  | n :: ns, hnd, hf, G, base, hb => by
      have hn : n ∉ ns := (List.nodup_cons.mp hnd).1
      have hfn : f n ∉ n :: ns := hf n List.mem_cons_self
      have hfn' : f n ≠ n := fun e => hfn (by rw [e]; exact List.mem_cons_self)
      have hfns : f n ∉ ns := fun h => hfn (List.mem_cons_of_mem _ h)
      have hfm : ∀ m ∈ ns, f m ≠ n := fun m hm e => hf m (List.mem_cons_of_mem _ hm) (by
        rw [e]; exact List.mem_cons_self)
      simp only [sumVars]
      have e₁ : ∀ a : Fin (range n), sumVars range ns (fun κ =>
          ((n :: ns).map fun n => if κ n = κ (f n) then (1 : ℂ) else 0).prod * G κ)
            (Function.update base n a.val) =
          (if a.val = base (f n) then (1 : ℂ) else 0) * G (fun k => if k ∈ ns then
            Function.update base n a.val (f k) else Function.update base n a.val k) := by
        intro a
        have ih := sumVars_force range f ns (List.nodup_cons.mp hnd).2
          (fun m hm hm' => hf m (List.mem_cons_of_mem _ hm) (List.mem_cons_of_mem _ hm'))
          (fun κ => (if κ n = κ (f n) then (1 : ℂ) else 0) * G κ) (Function.update base n a.val)
          (fun m hm => by rw [Function.update_of_ne (hfm m hm)]; exact hb m (List.mem_cons_of_mem _ hm))
        simp only [hn, hfns, ↓reduceIte, Function.update_self, Function.update_of_ne hfn'] at ih
        refine Eq.trans ?_ ih
        exact sumVars_congr _ _ _ _ _ fun κ => by simp only [List.map_cons, List.prod_cons]; ring
      rw [Finset.sum_congr rfl fun a _ => e₁ a,
        Fintype.sum_eq_single ⟨base (f n), hb n List.mem_cons_self⟩ fun a ha => by
          have h' : ¬ a.val = base (f n) := fun e => ha (Fin.ext e)
          simp only [h', ↓reduceIte, zero_mul]]
      simp only [↓reduceIte, one_mul]
      congr 1
      funext k
      by_cases hk : k ∈ ns
      · simp only [hk, ↓reduceIte, List.mem_cons, or_true, Function.update_of_ne (hfm k hk)]
      · by_cases hkn : k = n
        · subst hkn
          simp [hk]
        · simp only [hk, ↓reduceIte, List.mem_cons, hkn, false_or, Function.update_of_ne hkn]

/-- A sum over the names of a tuple is a sum over the colourings of its places. -/
theorem sumVars_ofFn (q : ℕ) : ∀ (k : ℕ) (e : Fin k → ℕ), Function.Injective e → ∀ (F : (Fin k → ℕ) → ℂ)
    (base : ℕ → ℕ), sumVars (fun _ => q) (List.ofFn e) (fun κ => F (fun i => κ (e i))) base =
      ∑ x : Fin k → Fin q, F (fun i => (x i).val)
  | 0, e, _, F, base => by
      simp only [List.ofFn_zero, sumVars, Finset.univ_unique, Finset.sum_singleton]
      congr 1
      funext i
      exact i.elim0
  | k + 1, e, he, F, base => by
      rw [List.ofFn_succ]
      simp only [sumVars]
      have hne : e 0 ∉ List.ofFn fun i : Fin k => e i.succ := by
        rw [List.mem_ofFn]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i (he hi)
      have e₁ : ∀ a : Fin q, sumVars (fun _ => q) (List.ofFn fun i : Fin k => e i.succ)
          (fun κ => F (fun i => κ (e i))) (Function.update base (e 0) a.val) =
          ∑ y : Fin k → Fin q, F (Fin.cons a.val fun i => (y i).val) := by
        intro a
        rw [← sumVars_ofFn q k (fun i => e i.succ) (fun i j h => Fin.succ_injective _ (he h))
          (fun y => F (Fin.cons a.val y)) (Function.update base (e 0) a.val)]
        refine sumVars_congr_on _ _ _ _ _ fun κ hv => ?_
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          rw [hv.2 _ hne, Function.update_self]
        · simp only [Fin.cons_succ]
      rw [Finset.sum_congr rfl fun a _ => e₁ a, ← Fintype.sum_prod_type',
        ← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin q)
          (fun p => F (Fin.cons p.1.val fun i => (p.2 i).val)) (fun x => F fun i => (x i).val) fun p => ?_]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.consEquiv]
      · simp [Fin.consEquiv]

/-- **A sum over the names of the vertices is a sum over the colourings of the vertices.** -/
theorem sumVars_vertices {V : Type} [Fintype V] [DecidableEq V] (q : ℕ) (g : V → ℕ) (hg : Function.Injective g)
    (F : (V → ℕ) → ℂ) (base : ℕ → ℕ) :
    sumVars (fun _ => q) ((Finset.univ.toList : List V).map g) (fun κ => F (fun v => κ (g v))) base =
      ∑ x : V → Fin q, F (fun v => (x v).val) := by
  set eV := Fintype.equivFin V
  have hperm : ((Finset.univ.toList : List V).map g).Perm (List.ofFn fun i => g (eV.symm i)) := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map hg)
      (List.nodup_ofFn.mpr fun i j h => eV.symm.injective (hg h))).mpr fun n => ?_
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_ofFn]
    exact ⟨fun ⟨v, hv⟩ => ⟨eV v, by simpa using hv⟩, fun ⟨i, hi⟩ => ⟨eV.symm i, hi⟩⟩
  rw [sumVars_perm _ hperm ((Finset.nodup_toList _).map hg)]
  have h := sumVars_ofFn q (Fintype.card V) (fun i => g (eV.symm i)) (fun i j h => eV.symm.injective (hg h))
    (fun y => F fun v => y (eV v)) base
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  exact (Fintype.sum_equiv (Equiv.arrowCongr eV (Equiv.refl _)) _ _ fun x => by simp).symm

/-! ### The black corners of the seed -/

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-- The root of a vertex is a dart at that vertex. -/
@[simp] theorem root_fst (v : V) : (SM.root v).1 = v := rfl

/-- The names of the root corners. -/
def rootNames : List ℕ := (Finset.univ.toList : List V).map fun v => SM.cnm (SM.root v)

/-- The names of the black corners after the root corners, `b_1, …, b_{m-1}` at every vertex. -/
def leafNames : List ℕ := (Finset.univ.toList : List V).flatMap fun v =>
  (List.range (SM.half v - 1)).map fun i => SM.leafName v (i + 1)

/-- The name of the root corner of the vertex of a corner name. -/
def rootOf (n : ℕ) : ℕ :=
  if h : n - 2 < Fintype.card SM.D then SM.cnm (SM.root ((Fintype.equivFin SM.D).symm ⟨n - 2, h⟩).1) else 0

/-- The root of a corner name is the corner name of the root of its vertex. -/
theorem rootOf_cnm (d : SM.D) : SM.rootOf (SM.cnm d) = SM.cnm (SM.root d.1) := by
  have h : SM.cnm d - 2 = SM.code d := by simp [cnm]
  unfold rootOf
  simp only [h, SM.code_lt d, ↓reduceDIte]
  simp [code]

/-- Every strip dart has even index. -/
theorem stripDart_even (v : V) (i : ℕ) : (SM.stripDart v i).2.val % 2 = 0 := by
  show (2 * i) % (2 * SM.half v) % 2 = 0
  rw [Nat.mul_mod_mul_left]
  omega

/-- In a good seed map, a dart is black exactly when its index is odd. -/
theorem colour_eq (hG : SM.Good) (d : SM.D) : SM.colour d = decide (d.2.val % 2 = 1) := by
  have h := SM.colour_parity (SM.rootBlack_of_good hG) d.1 d.2.val d.2.isLt
  rwa [show (⟨d.1, ⟨d.2.val, d.2.isLt⟩⟩ : SM.D) = d from rfl] at h

/-- **The black darts are the odd darts.** -/
theorem mem_blacks_iff (hG : SM.Good) {e : SM.D} : e ∈ SM.blacks.flatten ↔ e.2.val % 2 = 1 := by
  constructor
  · intro h
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp h
    have hc : SM.colour e = true := (hG.records.blackCycle L hL).2 e heL
    rw [SM.colour_eq hG] at hc
    simpa using hc
  · intro h
    have hc : SM.colour e = true := by rw [SM.colour_eq hG]; simpa using h
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp (hG.records.face_cover e)
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · exact List.mem_flatten.mpr ⟨L, hL, heL⟩
      · have : SM.colour e = false := (hG.records.whiteCycle L hL).2 e heL
        rw [hc] at this; exact absurd this (by decide)
    · have : SM.colour e = false := (hG.records.outerCycle L hL).2 e heL
      rw [hc] at this; exact absurd this (by decide)

/-- The pair of a dart is odd exactly when the dart is even. -/
theorem parity_right (hG : SM.Good) (d : SM.D) : (SM.right d).2.val % 2 = 1 ↔ d.2.val % 2 = 0 := by
  have h := SM.colour_right d
  rw [SM.colour_eq hG, SM.colour_eq hG] at h
  constructor
  · intro h'
    rw [show decide ((SM.right d).2.val % 2 = 1) = true from decide_eq_true h'] at h
    by_contra hc
    have : d.2.val % 2 = 1 := by omega
    simp [this] at h
  · intro h'
    have : ¬ d.2.val % 2 = 1 := by omega
    simp only [this, decide_false, Bool.not_false] at h
    simpa using h

/-- **The corner names of the seed state are the names of the even darts.** -/
theorem mem_corners (hG : SM.Good) {n : ℕ} :
    n ∈ SM.blacks.flatten.map (fun e => SM.cnm (SM.right e)) ↔ ∃ d : SM.D, d.2.val % 2 = 0 ∧ n = SM.cnm d := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨SM.right e, ?_, rfl⟩
    have h := (SM.parity_right hG (SM.right e)).mp
    rw [SM.right_invol] at h
    exact h ((SM.mem_blacks_iff hG).mp he)
  · rintro ⟨d, hd, rfl⟩
    exact ⟨SM.right d, (SM.mem_blacks_iff hG).mpr ((SM.parity_right hG d).mpr hd), by rw [SM.right_invol]⟩

/-- The root and leaf names are the corner names of the even darts. -/
theorem mem_rootLeaf {n : ℕ} :
    n ∈ SM.rootNames ++ SM.leafNames ↔ ∃ d : SM.D, d.2.val % 2 = 0 ∧ n = SM.cnm d := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact ⟨SM.root v, rfl, rfl⟩
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp h
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨SM.stripDart v (i + 1), SM.stripDart_even v _, rfl⟩
  · rintro ⟨⟨v, j⟩, hd, rfl⟩
    simp only at hd
    by_cases hj : j.val = 0
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ?_⟩)
      exact congrArg SM.cnm (Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm)))
    · have hjl := j.isLt
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v),
        List.mem_map.mpr ⟨j.val / 2 - 1, List.mem_range.mpr (by omega), ?_⟩⟩)
      show SM.cnm (SM.stripDart v (j.val / 2 - 1 + 1)) = SM.cnm ⟨v, j⟩
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      show (2 * (j.val / 2 - 1 + 1)) % (2 * SM.half v) = j.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- No root name is a leaf name. -/
theorem root_ne_leafName (v w : V) {i : ℕ} (hi : i < SM.half w - 1) : SM.cnm (SM.root v) ≠ SM.leafName w (i + 1) := by
  intro h
  have := congrArg (fun d : SM.D => d.2.val) (SM.cnm_injective h)
  simp only [root] at this
  rw [SM.stripDart_val w (by omega)] at this
  omega

/-- The root names are distinct. -/
theorem rootNames_nodup : SM.rootNames.Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => congrArg Sigma.fst (SM.cnm_injective h)

/-- The leaf names are distinct. -/
theorem leafNames_nodup : SM.leafNames.Nodup := by
  unfold leafNames
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => List.nodup_range.map_on fun i hi i' hi' h => ?_,
    (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hne => ?_⟩
  · have hi := List.mem_range.mp hi
    have hi' := List.mem_range.mp hi'
    have := SM.stripDart_injective v (by omega) (by omega) (SM.cnm_injective h)
    omega
  · rw [Function.onFun, List.disjoint_left]
    intro n hn hn'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i', -, h⟩ := List.mem_map.mp hn'
    exact hne (congrArg Sigma.fst (SM.cnm_injective h)).symm

/-- The root and leaf names together are distinct. -/
theorem rootLeaf_nodup : (SM.rootNames ++ SM.leafNames).Nodup := by
  refine List.nodup_append.mpr ⟨SM.rootNames_nodup, SM.leafNames_nodup, fun a ha b hb e => ?_⟩
  subst e
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, h⟩ := List.mem_map.mp hw
  exact SM.root_ne_leafName v w (List.mem_range.mp hi) h.symm

/-- In a good seed map, the corner names of the black faces are distinct. -/
theorem corners_nodup (hG : SM.Good) : (SM.blacks.flatten.map fun e => SM.cnm (SM.right e)).Nodup := by
  refine List.Nodup.map (fun d e h => SM.right.injective (SM.cnm_injective h)) ?_
  have := hG.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at this
  exact (List.nodup_append.mp (List.nodup_append.mp this).1).1

/-- **The black corners of the seed are the root corners and the corners after them.** -/
theorem corners_perm (hG : SM.Good) :
    (SM.blacks.flatten.map fun e => SM.cnm (SM.right e)).Perm (SM.rootNames ++ SM.leafNames) :=
  (List.perm_ext_iff_of_nodup (SM.corners_nodup hG) SM.rootLeaf_nodup).mpr fun _ =>
    (SM.mem_corners hG).trans SM.mem_rootLeaf.symm

/-- The corner name of every even dart is the name of a black corner. -/
theorem cnm_mem_corners (hG : SM.Good) {d : SM.D} (hd : d.2.val % 2 = 0) :
    SM.cnm d ∈ SM.blacks.flatten.map fun e => SM.cnm (SM.right e) :=
  (SM.mem_corners hG).mpr ⟨d, hd, rfl⟩

/-- An even dart is a root, or its corner is a corner after the root. -/
theorem even_cases {d : SM.D} (hd : d.2.val % 2 = 0) : d = SM.root d.1 ∨ SM.cnm d ∈ SM.leafNames := by
  by_cases h : d.2.val = 0
  · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
  · right
    rcases List.mem_append.mp (SM.mem_rootLeaf.mpr ⟨d, hd, rfl⟩) with h' | h'
    · obtain ⟨v, -, e⟩ := List.mem_map.mp h'
      have := SM.cnm_injective e
      subst this
      exact absurd rfl h
    · exact h'

/-! ### The value as a sum over the colourings of the vertices -/

/-- The factor of a vertex without the indicators of its corners after the root. -/
def vertexMark (κ : ℕ → ℕ) (v : V) : ℂ :=
  (vcp v).const * (vcp v).field (κ (SM.cnm (SM.root v))) *
      EK.gauge (SM.shore v) (κ (SM.cnm (SM.root v))) ^ (vcp v).grade *
    ((SM.markOf v).map fun k => if κ (SM.cnm (SM.root v)) = κ k then (1 : ℂ) else 0).prod

/-- The indicators of the corners after the roots leave the factors of the vertices. -/
theorem vertexFactor_prod (κ : ℕ → ℕ) :
    ((Finset.univ.toList : List V).map (SM.vertexFactor EK vcp κ)).prod =
      (SM.leafNames.map fun n => if κ n = κ (SM.rootOf n) then (1 : ℂ) else 0).prod *
        ((Finset.univ.toList : List V).map (SM.vertexMark EK vcp κ)).prod := by
  unfold leafNames
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  have e : ∀ i, (if κ (SM.leafName v (i + 1)) = κ (SM.rootOf (SM.leafName v (i + 1))) then (1 : ℂ) else 0) =
      if κ (SM.leafName v (i + 1)) = κ (SM.cnm (SM.root v)) then (1 : ℂ) else 0 := by
    intro i
    rw [leafName, SM.rootOf_cnm, stripDart_fst]
  simp only [Function.comp_apply, List.map_map, Function.comp_def, e, vertexFactor, vertexMark]
  ring

/-- The factor of a vertex at the colour `p` of its root, the marks at the colours `m₁, m₂`. -/
def vertexCol (m₁ m₂ : ℕ) (v : V) (p : ℕ) : ℂ :=
  (vcp v).const * (vcp v).field p * EK.gauge (SM.shore v) p ^ (vcp v).grade *
    ((SM.markOf v).map fun k => if p = markBase m₁ m₂ k then (1 : ℂ) else 0).prod

variable (Kt) in
/-- The host traces at the colours `p` of the vertices. -/
def hostsCol (p : V → ℕ) : ℂ := (SM.blacks.map fun ds => Matrix.trace ((ds.map fun e =>
  cornerAt Kt (SM.shore (SM.right e).1) (p (SM.right e).1)).prod)).prod

/-- **The integrand at a colouring of the vertices**: the host traces, the factors of the vertices and the incidence
sums of the pairs. -/
def colVal (m₁ m₂ : ℕ) (p : V → ℕ) : ℂ :=
  SM.hostsCol Kt p * (((Finset.univ.toList : List V).map fun v => SM.vertexCol EK vcp m₁ m₂ v (p v)).prod *
    (SM.allPairs.map fun pr => EK.edgeSum (p pr.2.1) (p pr.1.1)).prod)

/-- Every mark is the first or second mark. -/
theorem markOf_mem {v : V} {k : ℕ} (h : k ∈ SM.markOf v) : k = markOne ∨ k = markTwo := by
  unfold markOf at h
  split_ifs at h <;> simp_all

/-- No corner name is a mark. -/
theorem cnm_ne_mark (d : SM.D) {v : V} {k : ℕ} (h : k ∈ SM.markOf v) : SM.cnm d ≠ k := by
  rcases SM.markOf_mem h with rfl | rfl
  · exact SM.cnm_ne_markOne d
  · exact SM.cnm_ne_markTwo d

/-- **The value of the seed state is a sum over the colourings of the vertices** (Lemma 14.21: the
colour is copied along
the stem): every corner after a root reads the colour of the root. -/
theorem value_eq_sum (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (m₁ m₂ : ℕ) :
    (SM.state EK vcp).value Kt m₁ m₂ = ∑ x : V → Fin Kt.q, SM.colVal EK vcp m₁ m₂ fun v => (x v).val := by
  show sumVars (fun _ => Kt.q) (SM.blacks.flatten.map fun e => SM.cnm (SM.right e)) (fun κ =>
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
      (fun ℓ => (SM.state EK vcp).frame.integrand Kt κ ℓ) (fun _ => 0)) (markBase m₁ m₂) = _
  -- the sum over the legs at the visited colours
  have e₁ : ∀ κ, Visits (fun _ => Kt.q) (SM.blacks.flatten.map fun e => SM.cnm (SM.right e)) (markBase m₁ m₂) κ →
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.state EK vcp).frame.integrand Kt κ ℓ) (fun _ => 0) =
      (SM.leafNames.map fun n => if κ n = κ (SM.rootOf n) then (1 : ℂ) else 0).prod *
        (SM.hostsAt Kt κ * (((Finset.univ.toList : List V).map (SM.vertexMark EK vcp κ)).prod *
          (SM.allPairs.map fun pr =>
            EK.edgeSum (κ (SM.cnm (SM.root pr.2.1))) (κ (SM.cnm (SM.root pr.1.1)))).prod)) := by
    intro κ hv
    rw [SM.legSum EK vcp hG laws mate hV hg κ
      (fun v i => hv.1 _ (SM.cnm_mem_corners hG (SM.stripDart_even v i)))
      (fun v => hv.1 _ (SM.cnm_mem_corners hG rfl)) _, SM.vertexFactor_prod]
    ring
  rw [sumVars_congr_on _ _ _ _ _ e₁, sumVars_perm _ (SM.corners_perm hG) (SM.corners_nodup hG),
    sumVars_append]
  -- every corner after a root reads the colour of the root
  have e₂ : ∀ κ', Visits (fun _ => Kt.q) SM.rootNames (markBase m₁ m₂) κ' →
      sumVars (fun _ => Kt.q) SM.leafNames (fun κ =>
        (SM.leafNames.map fun n => if κ n = κ (SM.rootOf n) then (1 : ℂ) else 0).prod *
          (SM.hostsAt Kt κ * (((Finset.univ.toList : List V).map (SM.vertexMark EK vcp κ)).prod *
            (SM.allPairs.map fun pr =>
              EK.edgeSum (κ (SM.cnm (SM.root pr.2.1))) (κ (SM.cnm (SM.root pr.1.1)))).prod))) κ' =
        SM.colVal EK vcp m₁ m₂ fun v => κ' (SM.cnm (SM.root v)) := by
    intro κ' hv
    have hroot : ∀ n ∈ SM.leafNames, SM.rootOf n ∈ SM.rootNames := by
      intro n hn
      obtain ⟨v, -, hv'⟩ := List.mem_flatMap.mp hn
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv'
      rw [leafName, SM.rootOf_cnm, stripDart_fst]
      exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
    rw [sumVars_force _ SM.rootOf SM.leafNames SM.leafNames_nodup (fun n hn hn' =>
      (List.nodup_append.mp SM.rootLeaf_nodup).2.2 _ (hroot n hn) _ hn' rfl) _ κ'
      (fun n hn => hv.1 _ (hroot n hn))]
    -- the colours after the collapse
    have hev : ∀ d : SM.D, d.2.val % 2 = 0 →
        (if SM.cnm d ∈ SM.leafNames then κ' (SM.rootOf (SM.cnm d)) else κ' (SM.cnm d)) =
          κ' (SM.cnm (SM.root d.1)) := by
      intro d hd
      split_ifs with h
      · rw [SM.rootOf_cnm]
      · rcases SM.even_cases hd with e | e
        · rw [← e]
        · exact absurd e h
    have hmk : ∀ v, ∀ k ∈ SM.markOf v,
        (if k ∈ SM.leafNames then κ' (SM.rootOf k) else κ' k) = markBase m₁ m₂ k := by
      intro v k hk
      have h₁ : k ∉ SM.leafNames := fun h => by
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
        obtain ⟨i, -, e⟩ := List.mem_map.mp hw
        exact SM.cnm_ne_mark _ hk e
      have h₂ : k ∉ SM.rootNames := fun h => by
        obtain ⟨w, -, e⟩ := List.mem_map.mp h
        exact SM.cnm_ne_mark _ hk e
      simp only [h₁, ↓reduceIte]
      exact hv.2 k h₂
    unfold colVal hostsAt hostsCol vertexMark vertexCol
    congr 1
    · congr 1
      refine List.map_congr_left fun ds hds => ?_
      congr 2
      refine List.map_congr_left fun e he => ?_
      have hb : e ∈ SM.blacks.flatten := List.mem_flatten.mpr ⟨ds, hds, he⟩
      beta_reduce
      rw [hev _ ((SM.parity_right hG _).mp (by rw [SM.right_invol]; exact (SM.mem_blacks_iff hG).mp hb))]
    · congr 1
      · congr 1
        refine List.map_congr_left fun v _ => ?_
        simp only [hev _ (show (SM.root v).2.val % 2 = 0 from rfl), root_fst]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
        rw [hmk v k hk]
      · congr 1
        refine List.map_congr_left fun pr _ => ?_
        simp only [hev _ (show (SM.root pr.2.1).2.val % 2 = 0 from rfl),
          hev _ (show (SM.root pr.1.1).2.val % 2 = 0 from rfl), root_fst]
  rw [sumVars_congr_on _ _ _ _ _ e₂]
  exact sumVars_vertices Kt.q (fun v => SM.cnm (SM.root v))
    (fun v w h => congrArg Sigma.fst (SM.cnm_injective h)) _ _

/-! ### The integrand at a colouring -/

/-- Applying a permutation to a cycle list permutes it. -/
theorem _root_.SymPlGH.Decision.Even.Open.IsCycleList.map_self_perm {D : Type} {p : Equiv.Perm D} {l : List D}
    (h : IsCycleList p l) : (l.map p).Perm l := by
  have e : l.map p = l.rotate 1 := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_rotate]
    exact h.2.2 i (by simpa using h₁)
  rw [e]
  exact List.rotate_perm l 1

/-- The corner entry at a colour index is the corner of the Hadamard matrix. -/
theorem cornerAt_val (s : Bool) (a : Fin Kt.q) : cornerAt Kt s a.val = corner Kt.H s a := by
  simp [cornerAt]

/-- The entry of the Hadamard matrix at colour indices is its entry. -/
theorem natEntry_val (a b : Fin Kt.q) : natEntry Kt.H a.val b.val = Kt.H a b := by
  simp [natEntry]

/-- **The host traces at a colouring** (Lemma 14.21: the host traces multiply the inner products of consecutive
rank-one vectors around the black walks): one inner product for every black dart, from the corner at its vertex to the
corner at the other end of its edge. -/
theorem hostsCol_eq (hG : SM.Good) (x : V → Fin Kt.q) :
    SM.hostsCol Kt (fun v => (x v).val) = (SM.blacks.flatten.map fun e =>
      cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod := by
  unfold hostsCol
  rw [List.map_flatten, List.prod_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun ds hds => ?_
  have hc := (hG.records.blackCycle ds hds).1
  simp only [Function.comp_apply, cornerAt_val, corner_eq_vecMulVec]
  rw [trace_cycle hc]
  have e₁ : (ds.map fun e => cornerV Kt.H (SM.shore (SM.right e).1) (x (SM.right e).1) ⬝ᵥ
      cornerU Kt.H (SM.shore (SM.right (facePerm SM.S e)).1) (x (SM.right (facePerm SM.S e)).1)) =
      (ds.map (facePerm SM.S)).map fun e =>
        cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1) := by
    rw [List.map_map]
    rfl
  rw [e₁, (hc.map_self_perm.map _).prod_eq]

/-- The inner product of a black dart: `\overline{H_{xy}}` at a dart of `R`, `q^{-1} H_{xy}` at a dart of `L`, `x` the
colour of the end of `L` and `y` of the end of `R`. -/
theorem hostPair_eq (e : SM.D) (x : V → Fin Kt.q) :
    cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1) =
      if SM.shore e.1 then star (Kt.H (x (SM.right e).1) (x e.1))
      else (Kt.q : ℂ)⁻¹ * Kt.H (x e.1) (x (SM.right e).1) := by
  rw [SM.shore_right]
  cases SM.shore e.1
  · simp only [Bool.not_false, cornerPair_LR, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.not_true, cornerPair_RL, ↓reduceIte]

/-- Under the entrance laws every gauge value is nonzero. -/
theorem _root_.SymPlGH.Decision.Even.Open.EntKit.gauge_ne {letters : List ℕ} (laws : EK.Laws letters) (s : Bool)
    {x : ℕ} (hx : x < Kt.q) : EK.gauge s x ≠ 0 := by
  intro h
  have := laws.gauge_pow s x hx
  rw [h, zero_pow (by have := laws.npos; omega)] at this
  exact zero_ne_one this

/-- Under the entrance laws the edge sum is the edge constant times the squared Hadamard entry and
    the inverse gauges. -/
theorem _root_.SymPlGH.Decision.Even.Open.EntKit.edgeSum_eq {letters : List ℕ} (laws : EK.Laws letters) {x y : ℕ}
    (hx : x < Kt.q) (hy : y < Kt.q) :
    EK.edgeSum x y = EK.econst * natEntry Kt.H x y ^ 2 * (EK.gauge false x)⁻¹ * (EK.gauge true y)⁻¹ := by
  have h := EK.edgeSum_law laws hx hy
  have h₁ := EK.gauge_ne laws false hx
  have h₂ := EK.gauge_ne laws true hy
  have e : EK.edgeSum x y = (EK.gauge false x)⁻¹ * (EK.gauge true y)⁻¹ *
      (EK.gauge false x * EK.gauge true y * EK.edgeSum x y) := by
    field_simp
  rw [e, h]
  ring

/-- **The incidence sums of the pairs at a colouring** (Lemma 14.21: each `R → L` edge receives `H_{xy}^2` from `E`):
`c_E H_{xy}^2` at every black dart of `R`, and the inverse gauges of the colours of the vertices, one for every white
corner. -/
theorem pairs_col (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters) (x : V → Fin Kt.q) :
    (SM.allPairs.map fun pr => EK.edgeSum (x pr.2.1).val (x pr.1.1).val).prod =
      ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
          EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod *
        ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod := by
  have e₁ : ∀ pr ∈ SM.allPairs, EK.edgeSum (x pr.2.1).val (x pr.1.1).val =
      (EK.econst * natEntry Kt.H (x (SM.right pr.1).1).val (x pr.1.1).val ^ 2) *
        ((EK.gauge (SM.shore pr.1.1) (x pr.1.1).val)⁻¹ * (EK.gauge (SM.shore pr.2.1) (x pr.2.1).val)⁻¹) := by
    intro pr hpr
    obtain ⟨-, -, hR, hL, hpsi⟩ := SM.allPairs_shape hG pr hpr
    rw [EK.edgeSum_eq laws (x _).isLt (x _).isLt, hR, hL, hpsi, SM.psi_fst]
    ring
  rw [List.map_congr_left e₁, List.prod_map_mul]
  congr 1
  · rw [show (SM.allPairs.map fun pr => EK.econst * natEntry Kt.H (x (SM.right pr.1).1).val (x pr.1.1).val ^ 2) =
        (SM.allPairs.map Prod.fst).map (fun d => EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2)
        from by rw [List.map_map]; rfl, ((SM.allPairs_fst hG).map _).prod_eq]
  · rw [← SM.prod_pairs (fun y => (EK.gauge (SM.shore y.1) (x y.1).val)⁻¹) SM.allPairs,
      ((SM.allPairs_corners hG).map _).prod_eq, SM.prod_whiteCorners]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [whiteDart_fst, List.map_const', List.length_range, List.prod_replicate]

/-- **The gauge of a coupon is the gauge of the half-degree of its vertex** (Lemma 14.21: the chain starts with
`B_{f,j}` for
`j ≡ m mod h`): along the chain the grades go down by one modulo the period. -/
theorem gauge_gr (v : V) (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) {γ : ℂ} (hγ : γ ^ EK.N = 1) :
    ∀ i, 1 ≤ i → i ≤ SM.half v → γ ^ SM.gr EK vcp v i = γ ^ i
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by rw [hg.bottom]
  | i + 2, _, hi => by
      have ih := gauge_gr v hg hγ (i + 1) (by omega) (by omega)
      have hs := hg.step (i + 1) (by omega) (by omega)
      simp only [show i + 1 + 1 = i + 2 by omega] at hs
      have hr := hg.range (i + 2) (by omega) hi
      unfold predGrade at hs
      split_ifs at hs with h1
      · rw [h1, pow_one, show i + 2 = (i + 1) + 1 by omega, pow_succ, ← ih, hs, hγ, one_mul]
      · have : SM.gr EK vcp v (i + 2) = SM.gr EK vcp v (i + 1) + 1 := by omega
        rw [this, pow_succ, ih]
        ring

/-- Under chain grades the gauge powers at a vertex cancel. -/
theorem gauge_cancel (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) {letters : List ℕ}
    (laws : EK.Laws letters) (v : V) {p : ℕ} (hp : p < Kt.q) :
    EK.gauge (SM.shore v) p ^ (vcp v).grade * ((EK.gauge (SM.shore v) p)⁻¹) ^ SM.half v = 1 := by
  have h := SM.gauge_gr EK vcp v (hg v) (laws.gauge_pow (SM.shore v) p hp) (SM.half v) (SM.half_pos v) le_rfl
  rw [SM.gr_top EK vcp v] at h
  rw [h, ← mul_pow, mul_inv_cancel₀ (EK.gauge_ne laws _ hp), one_pow]

/-- The product of the mark indicators over the vertices is the indicator of the two port colours. -/
theorem marks_prod (hG : SM.Good) (m₁ m₂ : ℕ) (x : V → Fin Kt.q) :
    ((Finset.univ.toList : List V).map fun v =>
      ((SM.markOf v).map fun k => if (x v).val = markBase m₁ m₂ k then (1 : ℂ) else 0).prod).prod =
    (if (x SM.port₁).val = m₁ then (1 : ℂ) else 0) * (if (x SM.port₂).val = m₂ then (1 : ℂ) else 0) := by
  rw [Finset.prod_map_toList, Fintype.prod_eq_mul SM.port₁ SM.port₂ hG.ports_ne]
  · simp [markOf, Ne.symm hG.ports_ne, markBase, markOne, markTwo]
  · intro v hv
    simp [markOf, hv.1, hv.2]

/-- The product over a filtered list is the product of the conditional factors. -/
theorem prod_filter_map {α : Type} (c : α → Bool) (f : α → ℂ) : ∀ l : List α,
    ((l.filter c).map f).prod = (l.map fun a => if c a then f a else 1).prod
  | [] => rfl
  | a :: l => by
      by_cases h : c a <;> simp [h, prod_filter_map c f l]

/-- The end of `L` of a black dart. -/
def lEnd (d : SM.D) : V := if SM.shore d.1 then (SM.right d).1 else d.1

/-- The end of `R` of a black dart. -/
def rEnd (d : SM.D) : V := if SM.shore d.1 then d.1 else (SM.right d).1

/-- **The integrand at a colouring** (Lemma 14.21: since `H_{xy}^2 \overline{H_{xy}} = H_{xy}` the value is the required
one): the constants and the fields of the coupons, the marks at their ports, and on every black dart `c_E H_{xy}` at
a dart of `R`, `q^{-1} H_{xy}` at a dart of `L`. -/
theorem colVal_eq (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) (hH : Kt.H.IsHadamard) (m₁ m₂ : ℕ)
    (x : V → Fin Kt.q) :
    SM.colVal EK vcp m₁ m₂ (fun v => (x v).val) =
      (((Finset.univ.toList : List V).map fun v => (vcp v).const * (vcp v).field (x v).val).prod *
          ((if (x SM.port₁).val = m₁ then (1 : ℂ) else 0) * (if (x SM.port₂).val = m₂ then (1 : ℂ) else 0))) *
        (SM.blacks.flatten.map fun e => (if SM.shore e.1 then EK.econst else (Kt.q : ℂ)⁻¹) *
          Kt.H (x (SM.lEnd e)) (x (SM.rEnd e))).prod := by
  unfold colVal
  rw [SM.hostsCol_eq hG, SM.pairs_col EK hG laws, ← SM.marks_prod hG m₁ m₂ x]
  -- the gauges cancel at every vertex
  have hv : ((Finset.univ.toList : List V).map fun v => SM.vertexCol EK vcp m₁ m₂ v (x v).val).prod *
      ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod =
      ((Finset.univ.toList : List V).map fun v => (vcp v).const * (vcp v).field (x v).val).prod *
        ((Finset.univ.toList : List V).map fun v =>
          ((SM.markOf v).map fun k => if (x v).val = markBase m₁ m₂ k then (1 : ℂ) else 0).prod).prod := by
    rw [← List.prod_map_mul, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    have := SM.gauge_cancel EK vcp hg laws v (x v).isLt
    unfold vertexCol
    linear_combination ((vcp v).const * (vcp v).field (x v).val *
      ((SM.markOf v).map fun k => if (x v).val = markBase m₁ m₂ k then (1 : ℂ) else 0).prod) * this
  -- every black dart of `R` receives `c_E H^2` and gives `\overline{H}`
  have hb : (SM.blacks.flatten.map fun e =>
      cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod *
      ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
        EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod =
      (SM.blacks.flatten.map fun e => (if SM.shore e.1 then EK.econst else (Kt.q : ℂ)⁻¹) *
        Kt.H (x (SM.lEnd e)) (x (SM.rEnd e))).prod := by
    rw [prod_filter_map, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [SM.hostPair_eq e x, natEntry_val]
    unfold lEnd rEnd
    cases h : SM.shore e.1
    · simp
    · simp only [↓reduceIte]
      have hu : star (Kt.H (x (SM.right e).1) (x e.1)) * Kt.H (x (SM.right e).1) (x e.1) = 1 :=
        Unitary.star_mul_self_of_mem (hH.apply_mem _ _)
      linear_combination (EK.econst * Kt.H (x (SM.right e).1) (x e.1)) * hu
  calc _ = ((Finset.univ.toList : List V).map fun v => SM.vertexCol EK vcp m₁ m₂ v (x v).val).prod *
        ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod *
        ((SM.blacks.flatten.map fun e =>
          cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod *
        ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
          EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod) := by ring
    _ = _ := by rw [hv, hb]

/-- **The colour sum of a seed map** (for Theorem 42.1): over the colourings of the vertices with
the ports at the colours
`a, b`, the fields `F` at the vertices and `B` on every black dart, read from its end of `L` to its end of `R`. -/
def mapSum {q : ℕ} (B : Matrix (Fin q) (Fin q) ℂ) (F : V → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ∑ x : V → Fin q, (if (x SM.port₁).val = a then (1 : ℂ) else 0) * (if (x SM.port₂).val = b then (1 : ℂ) else 0) *
    (∏ v, F v (x v).val) * (SM.blacks.flatten.map fun d => B (x (SM.lEnd d)) (x (SM.rEnd d))).prod

/-- **The constant of the seed**: the constants of the vertex coupons, `c_E` at every black dart of `R` and `q^{-1}`
at every black dart of `L`. -/
def seedConst : ℂ :=
  (∏ v, (vcp v).const) * (SM.blacks.flatten.map fun d => if SM.shore d.1 then EK.econst else (Kt.q : ℂ)⁻¹).prod

/-- **The value of the seed state** (Lemma 14.21: the value is the required one up to the stated global scalar at every
assignment of the marks): at the colours `m₁, m₂` of the marks, the constant of the seed times the colour sum of the
seed map with the fields of the coupons and `H`. -/
theorem value_state (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (hH : Kt.H.IsHadamard) (m₁ m₂ : ℕ) :
    (SM.state EK vcp).value Kt m₁ m₂ = SM.seedConst EK vcp * SM.mapSum Kt.H (fun v => (vcp v).field) m₁ m₂ := by
  rw [SM.value_eq_sum EK vcp hG laws mate hV hg m₁ m₂, mapSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [SM.colVal_eq EK vcp hG laws hg hH m₁ m₂ x, seedConst, List.prod_map_mul, ← Finset.prod_map_toList,
    ← Finset.prod_map_toList (f := fun v => (vcp v).field (x v).val), List.prod_map_mul]
  ring

end SeedMap

end SymPlGH.Decision.Even.Open
