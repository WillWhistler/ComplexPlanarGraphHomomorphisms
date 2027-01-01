module

public import SymPlGH.Paper.Census.Interfaces
public import SymPlGH.Paper.Census.PathContraction
public import SymPlGH.Problem.Graph.GraphPlanarityDecision

/-!
# Subdivisions of `K₅` and `K₃,₃` have no plane drawing

Section 50.4. `K₅` and `K₃,₃` are not plane: the verified planarity test rejects them. A code
containing a subdivision of one of them, described by a `KuratowskiCert`, is not plane: drawing
each edge of `K₅` or `K₃,₃` along its path (`isPlane_of_pathSystem`) would give a plane drawing
of `K₅` or `K₃,₃`.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The code of `K₅`, with its edges in the order of `KuratowskiCert.pairs`. -/
def k5Code : GraphCode :=
  ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]⟩

/-- The code of `K₃,₃`, with its edges in the order of `KuratowskiCert.pairs`. -/
def k33Code : GraphCode :=
  ⟨6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]⟩

set_option maxRecDepth 100000 in
theorem graphPlanarDecision_k5Code : graphPlanarDecision k5Code = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem graphPlanarDecision_k33Code : graphPlanarDecision k33Code = false := by decide +kernel

/-- **`K₅` is not plane.** -/
theorem not_planeCode_k5Code : ¬ PlaneCode k5Code := by
  rintro ⟨h, hp⟩
  have := (graphPlanarDecision_iff_isPlane k5Code h).2 hp
  rw [graphPlanarDecision_k5Code] at this
  exact Bool.false_ne_true this

/-- **`K₃,₃` is not plane.** -/
theorem not_planeCode_k33Code : ¬ PlaneCode k33Code := by
  rintro ⟨h, hp⟩
  have := (graphPlanarDecision_iff_isPlane k33Code h).2 hp
  rw [graphPlanarDecision_k33Code] at this
  exact Bool.false_ne_true this

/-- The code of `K₅` or `K₃,₃` named by a certificate. -/
def KuratowskiCert.code (c : KuratowskiCert) : GraphCode :=
  ⟨if c.k5 then 5 else 6, c.pairs⟩

theorem KuratowskiCert.code_of_k5 {c : KuratowskiCert} (h : c.k5 = true) : c.code = k5Code := by
  simp [KuratowskiCert.code, KuratowskiCert.pairs, h, k5Code]

theorem KuratowskiCert.code_of_not_k5 {c : KuratowskiCert} (h : c.k5 = false) :
    c.code = k33Code := by
  simp [KuratowskiCert.code, KuratowskiCert.pairs, h, k33Code]

theorem KuratowskiCert.pairs_spec (c : KuratowskiCert) :
    ∀ p ∈ c.pairs, p.1 < (if c.k5 then 5 else 6) ∧ p.2 < (if c.k5 then 5 else 6) ∧ p.1 ≠ p.2 := by
  unfold KuratowskiCert.pairs
  cases c.k5 <;> decide

/-! ### Lists -/

private theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem getD_inj_of_nodup {l : List ℕ} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (e : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
  exact (h.getElem_inj_iff).1 e

private theorem flatten_getD_inj {L : List (List ℕ)} (h : L.flatten.Nodup) {k k' j j' : ℕ}
    (hk : k < L.length) (hk' : k' < L.length) (hj : j < (L.getD k []).length)
    (hj' : j' < (L.getD k' []).length) (e : (L.getD k []).getD j 0 = (L.getD k' []).getD j' 0) :
    k = k' ∧ j = j' := by
  rw [List.nodup_flatten] at h
  by_cases hkk : k = k'
  · subst hkk
    refine ⟨rfl, getD_inj_of_nodup (h.1 _ ?_) hj hj' e⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · exfalso
    have hm : (L.getD k []).getD j 0 ∈ L.getD k [] := getD_mem_of_lt hj
    have hm' : (L.getD k []).getD j 0 ∈ L.getD k' [] := e ▸ getD_mem_of_lt hj'
    generalize (L.getD k []).getD j 0 = x at hm hm'
    rw [List.getD_eq_getElem _ _ hk] at hm
    rw [List.getD_eq_getElem _ _ hk'] at hm'
    have hp := List.pairwise_iff_getElem.1 h.2
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
    · exact hp k k' hk hk' hlt hm hm'
    · exact hp k' k hk' hk hlt hm' hm

/-! ### Soundness -/

/-- A plane code containing the subdivision described by a certificate makes the code of `K₅` or
`K₃,₃` named by it plane. -/
theorem KuratowskiCert.planeCode_code {g : GraphCode} {c : KuratowskiCert} (hg : g.Valid)
    (hc : c.Valid g) (hp : PlaneCode g) : PlaneCode c.code := by
  obtain ⟨h, hplane⟩ := hp
  obtain ⟨hbn, hbl, hbv, hpl, hnd, hev, hw⟩ := hc
  choose! W hW using hw
  have hspec := c.pairs_spec
  have hKv : c.code.Valid := fun e =>
    have := hspec _ (List.get_mem c.pairs e)
    ⟨this.1, this.2.1⟩
  refine ⟨hKv, ?_⟩
  -- abbreviations
  have hbranch : ∀ i < (if c.k5 then 5 else 6), c.branch.getD i 0 < g.vertices := by
    intro i hi
    rw [← hbl] at hi
    exact hbv _ (getD_mem_of_lt hi)
  have hpos : 0 < g.vertices := by
    have := hbranch 0 (by split <;> omega)
    omega
  have hedge_lt : ∀ x < g.edges.length,
      (g.edges.getD x (0, 0)).1 < g.vertices ∧ (g.edges.getD x (0, 0)).2 < g.vertices := by
    intro x hx
    rw [List.getD_eq_getElem _ _ hx]
    exact hg ⟨x, hx⟩
  have hpairs_get : ∀ k (hk : k < c.pairs.length), c.pairs.getD k (0, 0) = c.pairs.get ⟨k, hk⟩ := by
    intro k hk
    rw [List.getD_eq_getElem _ _ hk]
    rfl
  have hPmem : ∀ k < c.pairs.length, ∀ j < (c.paths.getD k []).length,
      (c.paths.getD k []).getD j 0 < g.edges.length := by
    intro k hk j hj
    apply hev
    rw [List.mem_flatten]
    refine ⟨c.paths.getD k [], ?_, getD_mem_of_lt hj⟩
    rw [List.getD_eq_getElem _ _ (hpl ▸ hk)]
    exact List.getElem_mem _
  -- the ends of each walk
  have hends : ∀ k (hk : k < c.pairs.length),
      (W k).getD 0 0 = c.branch.getD (c.pairs.getD k (0, 0)).1 0 ∧
        (W k).getD (c.paths.getD k []).length 0 = c.branch.getD (c.pairs.getD k (0, 0)).2 0 := by
    intro k hk
    obtain ⟨-, hlen, hhead, hlast, -⟩ := hW k (hpl ▸ hk)
    constructor
    · cases hWk : W k with
      | nil => rw [hWk] at hhead; simp at hhead
      | cons x xs => rw [hWk] at hhead; simpa using hhead
    · rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel] at hlast
      rw [List.getD_eq_getElem?_getD, hlast]
      rfl
  have hL1 : ∀ k < c.pairs.length, 1 ≤ (c.paths.getD k []).length := by
    intro k hk
    by_contra h0
    have h0 : (c.paths.getD k []).length = 0 := by omega
    obtain ⟨e1, e2⟩ := hends k hk
    rw [h0] at e2
    have hp := hspec _ (List.getElem_mem hk)
    rw [hpairs_get k hk] at e1 e2
    have := getD_inj_of_nodup hbn (hbl ▸ hp.1) (hbl ▸ hp.2.1) (e1.symm.trans e2)
    exact hp.2.2 this
  have hWlen : ∀ k < c.pairs.length, (W k).length = (c.paths.getD k []).length + 1 :=
    fun k hk => (hW k (hpl ▸ hk)).2.1
  have hstep : ∀ k < c.pairs.length, ∀ j < (c.paths.getD k []).length,
      (g.edges.getD ((c.paths.getD k []).getD j 0) (0, 0) = ((W k).getD j 0, (W k).getD (j + 1) 0) ∨
        g.edges.getD ((c.paths.getD k []).getD j 0) (0, 0) =
          ((W k).getD (j + 1) 0, (W k).getD j 0)) :=
    fun k hk j hj => (hW k (hpl ▸ hk)).2.2.2.2.1 j hj
  -- every vertex of a walk is a vertex of `g`
  have hWv : ∀ k < c.pairs.length, ∀ i ≤ (c.paths.getD k []).length, (W k).getD i 0 < g.vertices := by
    intro k hk i hi
    rcases Nat.lt_or_ge i (c.paths.getD k []).length with hlt | hge
    · have hb := hedge_lt _ (hPmem k hk i hlt)
      rcases hstep k hk i hlt with he | he <;> rw [he] at hb
      · exact hb.1
      · exact hb.2
    · have hL := hL1 k hk
      have hj : i - 1 < (c.paths.getD k []).length := by omega
      have hb := hedge_lt _ (hPmem k hk _ hj)
      have hi' : i - 1 + 1 = i := by omega
      rcases hstep k hk _ hj with he | he <;> rw [he, hi'] at hb
      · exact hb.2
      · exact hb.1
  -- inner vertices of a walk are not branch vertices
  have hint : ∀ k < c.pairs.length, ∀ i, 1 ≤ i → i < (c.paths.getD k []).length →
      (W k).getD i 0 ∉ c.branch := by
    intro k hk i hi1 hiL hb
    obtain ⟨hnodup, hlen, -, -, -, hbr, -⟩ := hW k (hpl ▸ hk)
    obtain ⟨e1, e2⟩ := hends k hk
    rcases hbr _ (getD_mem_of_lt (by omega)) hb with he | he
    · have := getD_inj_of_nodup hnodup (by omega) (by omega) (he.trans e1.symm)
      omega
    · have := getD_inj_of_nodup hnodup (by omega) (by omega) (he.trans e2.symm)
      omega
  have hepos : 0 < g.edges.length := by
    have hn : 0 < c.pairs.length := by
      have := hspec
      unfold KuratowskiCert.pairs
      split <;> decide
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hPmem 0 hn 0 (hL1 0 hn))
  -- the data of the path system
  let n := c.code.edges.length
  let φ : Fin c.code.vertices → Fin g.vertices := fun w => ⟨c.branch.getD w 0, hbranch w w.2⟩
  let len : Fin n → ℕ := fun f => (c.paths.getD f []).length - 1
  let vs : Fin n → ℕ → Fin g.vertices := fun f i => ⟨(W f).getD i 0 % g.vertices, Nat.mod_lt _ hpos⟩
  let es : Fin n → ℕ → Fin g.edges.length := fun f j =>
    ⟨(c.paths.getD f []).getD j 0 % g.edges.length, Nat.mod_lt _ hepos⟩
  have hfp : ∀ f : Fin n, (f : ℕ) < c.paths.length := fun f => by rw [hpl]; exact f.2
  have hlen : ∀ f : Fin n, len f + 1 = (c.paths.getD f []).length := fun f => by
    have := hL1 f f.2
    show (c.paths.getD f []).length - 1 + 1 = _
    omega
  have hvs : ∀ (f : Fin n) i, i ≤ (c.paths.getD f []).length → (vs f i).val = (W f).getD i 0 :=
    fun f i hi => Nat.mod_eq_of_lt (hWv f f.2 i hi)
  have hes : ∀ (f : Fin n) j, j < (c.paths.getD f []).length →
      (es f j).val = (c.paths.getD f []).getD j 0 :=
    fun f j hj => Nat.mod_eq_of_lt (hPmem f f.2 j hj)
  have hG : ∀ (f : Fin n) j, j < (c.paths.getD f []).length →
      ((g.toGraph h).src (es f j)).val = (g.edges.getD ((c.paths.getD f []).getD j 0) (0, 0)).1 ∧
      ((g.toGraph h).dst (es f j)).val = (g.edges.getD ((c.paths.getD f []).getD j 0) (0, 0)).2 := by
    intro f j hj
    have hx := hPmem f f.2 j hj
    change (g.edges.get (es f j)).1 = _ ∧ (g.edges.get (es f j)).2 = _
    rw [List.getD_eq_getElem _ _ hx, List.get_eq_getElem]
    simp only [hes f j hj, and_self]
  refine isPlane_of_pathSystem hplane (c.code.toGraph hKv) φ ?_ len vs es ?_ ?_ ?_ ?_ ?_ ?_
  · -- injective on branch vertices
    intro w w' hww
    apply Fin.ext
    have := congrArg Fin.val hww
    exact getD_inj_of_nodup hbn (hbl ▸ w.2) (hbl ▸ w'.2) this
  · intro f
    apply Fin.ext
    rw [hvs f 0 (Nat.zero_le _), (hends f f.2).1, hpairs_get f f.2]
    rfl
  · intro f
    apply Fin.ext
    rw [hlen f, hvs f _ le_rfl, (hends f f.2).2, hpairs_get f f.2]
    rfl
  · intro f j hj
    have hj' : j < (c.paths.getD f []).length := by have := hlen f; omega
    obtain ⟨hs, hd⟩ := hG f j hj'
    have hv1 := hvs f j hj'.le
    have hv2 := hvs f (j + 1) hj'
    rcases hstep f f.2 j hj' with he | he
    · left
      rw [he] at hs hd
      exact ⟨Fin.ext (hs.trans hv1.symm), Fin.ext (hd.trans hv2.symm)⟩
    · right
      rw [he] at hs hd
      exact ⟨Fin.ext (hs.trans hv2.symm), Fin.ext (hd.trans hv1.symm)⟩
  · intro f f' j j' hj hj' he
    have hj1 : j < (c.paths.getD f []).length := by have := hlen f; omega
    have hj1' : j' < (c.paths.getD f' []).length := by have := hlen f'; omega
    have := congrArg Fin.val he
    rw [hes f j hj1, hes f' j' hj1'] at this
    obtain ⟨hk, hjj⟩ := flatten_getD_inj hnd (hfp f) (hfp f') hj1 hj1' this
    exact ⟨Fin.ext hk, hjj⟩
  · intro f f' i i' hi1 hin hi1' hin' he
    have hiL : i < (c.paths.getD f []).length := by have := hlen f; omega
    have hiL' : i' < (c.paths.getD f' []).length := by have := hlen f'; omega
    have hv := congrArg Fin.val he
    rw [hvs f i hiL.le, hvs f' i' hiL'.le] at hv
    by_cases hff : f = f'
    · subst hff
      exact ⟨rfl, getD_inj_of_nodup (hW f (hfp f)).1 (by rw [hWlen f f.2]; omega)
        (by rw [hWlen f f.2]; omega) hv⟩
    · exfalso
      have hne : (f' : ℕ) ≠ f := fun h => hff (Fin.ext h).symm
      have hni := hint f f.2 i hi1 hiL
      have hmem : (W f).getD i 0 ∈ W f := getD_mem_of_lt (by rw [hWlen f f.2]; omega)
      have hdis := (hW f (hfp f)).2.2.2.2.2.2 f' (hfp f') hne _ hmem hni
        _ (getD_mem_of_lt hiL')
      rw [hv] at hdis
      rcases hstep f' f'.2 i' hiL' with hs | hs <;> rw [hs] at hdis
      · exact hdis.1 rfl
      · exact hdis.2 rfl
  · intro f i hi1 hin w he
    have hiL : i < (c.paths.getD f []).length := by have := hlen f; omega
    have hv := congrArg Fin.val he
    rw [hvs f i hiL.le] at hv
    apply hint f f.2 i hi1 hiL
    rw [hv]
    exact getD_mem_of_lt (hbl ▸ w.2)

/-- **A code containing a subdivision of `K₅` or `K₃,₃` has no plane drawing** (Section 50.4). -/
theorem kuratowskiSound : KuratowskiSoundStatement := by
  intro g c hg hc hp
  have hcode := KuratowskiCert.planeCode_code hg hc hp
  cases hk : c.k5
  · rw [KuratowskiCert.code_of_not_k5 hk] at hcode
    exact not_planeCode_k33Code hcode
  · rw [KuratowskiCert.code_of_k5 hk] at hcode
    exact not_planeCode_k5Code hcode

end SymPlGH.Paper.Census
