module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideInv
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Paper.Section14RecordMoveWLPHubTree

/-!
# The value of the subdivided state (proof of Lemma 14.11)

Subdividing the edge of a dart `a` of the outer face of an unmarked state (`OState.subdivide`) keeps its value
(`OState.value_subdivide`). The old parts of the integrand read the colours of names below the fresh names only: the
leaves of the root trees are corner names, the fringe trees have no leaves. The two new corners sit in the host word
of the black face of `b = right a`, as the corner projections `cornerAt (shore a) y` and `cornerAt (!shore a) x` just
before the edge of `p₁`, which carries the fringes of the old edge of `b`; the new root trees are empty COPY vertices.
Summing the two fresh colours, each sum of corner projections is the identity (`sum_corner`); the readings of the white
faces are unchanged (`OState.subdivide_reading_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

/-- The colours `κ` with the two fresh names coloured `x` and `y`. -/
def freshUpd (cn : ℕ) (κ : ℕ → ℕ) (x y : ℕ) : ℕ → ℕ :=
  Function.update (Function.update κ cn x) (cn + 1) y

theorem freshUpd_lt (cn : ℕ) (κ : ℕ → ℕ) (x y : ℕ) {n : ℕ} (hn : n < cn) :
    freshUpd cn κ x y n = κ n := by
  unfold freshUpd
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem freshUpd_fst (cn : ℕ) (κ : ℕ → ℕ) (x y : ℕ) : freshUpd cn κ x y cn = x := by
  unfold freshUpd
  rw [Function.update_of_ne (by omega), Function.update_self]

theorem freshUpd_snd (cn : ℕ) (κ : ℕ → ℕ) (x y : ℕ) : freshUpd cn κ x y (cn + 1) = y := by
  unfold freshUpd
  rw [Function.update_self]

theorem fringeMat_nil (Kt : OpenKit) (κ ℓ : ℕ → ℕ) : fringeMat Kt [] κ ℓ = 1 := by
  simp [fringeMat]

/-- A fringe interval of trees without leaves reads no colour. -/
theorem fringeMat_congr_colours (Kt : OpenKit) {fs : List (Bool × CTree)} (hfs : ∀ f ∈ fs, f.2.leaves = [])
    (κ κ' ℓ : ℕ → ℕ) : fringeMat Kt fs κ' ℓ = fringeMat Kt fs κ ℓ := by
  unfold fringeMat
  congr 1
  refine List.map_congr_left fun f hf => ?_
  congr 1
  funext x
  exact CTree.val_congr_colours _ _ ℓ fun k hk => by simp [hfs f hf] at hk

theorem hostWord_append (Kt : OpenKit) {E : Type} (dc : Deco E) (l₁ l₂ : List E) (κ ℓ : ℕ → ℕ) :
    dc.hostWord Kt (l₁ ++ l₂) κ ℓ = dc.hostWord Kt l₁ κ ℓ * dc.hostWord Kt l₂ κ ℓ := by
  simp [Deco.hostWord, List.map_append, List.prod_append]

theorem hostWord_cons (Kt : OpenKit) {E : Type} (dc : Deco E) (e : E) (l : List E) (κ ℓ : ℕ → ℕ) :
    dc.hostWord Kt (e :: l) κ ℓ = (fringeMat Kt (dc.fringes e) κ ℓ *
      cornerAt Kt (dc.shore (dc.right e)) (κ (dc.cname (dc.right e)))) * dc.hostWord Kt l κ ℓ := by
  simp [Deco.hostWord]

/-- **Two summed corner projections** inside a trace. -/
theorem sum_corner_trace (Kt : OpenKit) (hH : Kt.H.IsHadamard) (hq : (Kt.q : ℂ) ≠ 0) (s t : Bool) (c : ℂ)
    (A B : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) :
    ∑ x : Fin Kt.q, ∑ y : Fin Kt.q,
        c * Matrix.trace (A * (cornerAt Kt s y.val * (cornerAt Kt t x.val * B))) = c * Matrix.trace (A * B) := by
  have hc : ∀ (u : Bool) (z : Fin Kt.q), cornerAt Kt u z.val = corner Kt.H u z := fun u z => by
    unfold cornerAt; simp [z.isLt]
  simp only [hc]
  have hM := sum_corner (Kt := Kt) hH hq s
  have hN := sum_corner (Kt := Kt) hH hq t
  calc ∑ x : Fin Kt.q, ∑ y : Fin Kt.q, c * Matrix.trace (A * (corner Kt.H s y * (corner Kt.H t x * B)))
      = ∑ x : Fin Kt.q, c * Matrix.trace (A * ((∑ y : Fin Kt.q, corner Kt.H s y) * (corner Kt.H t x * B))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    _ = ∑ x : Fin Kt.q, c * Matrix.trace (A * (corner Kt.H t x * B)) := by rw [hM]; simp
    _ = c * Matrix.trace (A * ((∑ x : Fin Kt.q, corner Kt.H t x) * B)) := by
        rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    _ = c * Matrix.trace (A * B) := by rw [hN, one_mul]

section Value

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (hu : UInv Kt letters decs PM st) {cn : ℕ} (hcf : ∀ x, st.black x = true → st.cname x < cn)

include hu hcf in
/-- The leaves of the root trees are corner names, below the fresh names. -/
theorem uinv_leaf_lt_freshName {v : VRec D} (hv : v ∈ st.verts) {k : ℕ} (hk : k ∈ v.tree.leaves) :
    k < cn := by
  have hi := (SymPlGH.Paper.Section14Record.CTree.mem_leaves_iff v.tree k).mp hk
  rw [hu.items v hv] at hi
  obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp hi
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hl
  unfold OState.cornerItems at hkl
  by_cases hb : st.black d = true
  · simp only [hb, ↓reduceIte, List.mem_singleton] at hkl
    rw [Sum.inr.inj hkl]
    exact hcf d hb
  · simp only [hb] at hkl
    obtain ⟨n, hn⟩ := hu.seg_legs d (by simpa using hb) _ hkl
    exact absurd hn (by simp)

variable (a : D)

include hu hcf in
/-- The root trees after the subdivision, at the fresh colours. -/
theorem subdivide_vertexProd (κ ℓ : ℕ → ℕ) (x y : ℕ) :
    (st.subdivide a cn).frame.vertexProd Kt (freshUpd cn κ x y) ℓ = st.frame.vertexProd Kt κ ℓ := by
  show ((st.verts.map (fun (v : VRec D) => (⟨.inl v.root, v.ds.map .inl, v.tree⟩ : VRec (D ⊕ Fin 4))) ++
      ([⟨.inr 1, [.inr 0], .copy .nil⟩, ⟨.inr 3, [.inr 2], .copy .nil⟩] : List (VRec (D ⊕ Fin 4)))).map
        fun (v : VRec (D ⊕ Fin 4)) => (st.subdivide a cn).deco.vertexVal Kt v (freshUpd cn κ x y) ℓ).prod =
    (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod
  rw [List.map_append, List.prod_append, List.map_map]
  have e₂ : (([⟨.inr 1, [.inr 0], .copy .nil⟩, ⟨.inr 3, [.inr 2], .copy .nil⟩] : List (VRec (D ⊕ Fin 4))).map
      fun v => (st.subdivide a cn).deco.vertexVal Kt v (freshUpd cn κ x y) ℓ).prod = 1 := by
    simp [Deco.vertexVal, CTree.val, CForest.val]
  rw [e₂, mul_one]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  show v.tree.val (Kt.strand (st.C.shore v.root)) (freshUpd cn κ x y (st.cname v.root)) (freshUpd cn κ x y) ℓ =
    v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ
  rw [freshUpd_lt cn κ x y (hcf _ (hu.records.rootBlack _ (List.mem_map_of_mem hv)))]
  exact CTree.val_congr_colours _ _ ℓ fun k hk => freshUpd_lt cn κ x y (uinv_leaf_lt_freshName hu hcf hv hk)

include hu hcf in
/-- The factor of an old dart other than `a` and `b` in a host word, at the fresh colours. -/
theorem subdivide_hostFactor_inl {e : D} (h₁ : e ≠ a) (h₂ : e ≠ st.S.right a)
    (hbe : st.black (st.S.right e) = true) (κ ℓ : ℕ → ℕ) (x y : ℕ) :
    fringeMat Kt ((st.subdivide a cn).deco.fringes (.inl e)) (freshUpd cn κ x y) ℓ *
        cornerAt Kt ((st.subdivide a cn).deco.shore ((st.subdivide a cn).deco.right (.inl e)))
          (freshUpd cn κ x y ((st.subdivide a cn).deco.cname ((st.subdivide a cn).deco.right (.inl e)))) =
      fringeMat Kt (st.deco.fringes e) κ ℓ *
        cornerAt Kt (st.deco.shore (st.deco.right e)) (κ (st.deco.cname (st.deco.right e))) := by
  rw [st.subdivide_right_inl a cn h₁ h₂]
  have hf : (st.subdivide a cn).deco.fringes (.inl e) = st.fringes e := by
    simp [OState.deco, OState.subdivide, OState.subFringes, h₂]
  rw [hf, fringeMat_congr_colours Kt (fun f hf => (hu.fringe_ok e f hf).1)]
  show _ * cornerAt Kt (st.C.shore (st.S.right e)) (freshUpd cn κ x y (st.cname (st.S.right e))) = _
  rw [freshUpd_lt cn κ x y (hcf _ hbe)]
  rfl

include hu hcf in
/-- A host word of old darts other than `a` and `b`, at the fresh colours. -/
theorem subdivide_hostWord_inl {L : List D} (hL : ∀ z ∈ L, z ≠ a ∧ z ≠ st.S.right a)
    (hLb : ∀ z ∈ L, st.black (st.S.right z) = true) (κ ℓ : ℕ → ℕ) (x y : ℕ) :
    (st.subdivide a cn).deco.hostWord Kt (L.map .inl) (freshUpd cn κ x y) ℓ = st.deco.hostWord Kt L κ ℓ := by
  unfold Deco.hostWord
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  exact subdivide_hostFactor_inl hu hcf a (hL z hz).1 (hL z hz).2 (hLb z hz) κ ℓ x y

variable {ds : List D} (hp : st.pieces = [.face ds]) {a} (ha : a ∈ ds)

include hu hcf hp ha in
/-- **The host traces after the subdivision**: the two fresh corner projections sit inside the trace of the black face
of `b`, just before the old factor of `b`. -/
theorem subdivide_hostProd (κ ℓ : ℕ → ℕ) :
    ∃ (H₁ H₂ : ℂ) (A B : Matrix (Fin Kt.q) (Fin Kt.q) ℂ),
      (∀ x y : ℕ, (st.subdivide a cn).frame.hostProd Kt (freshUpd cn κ x y) ℓ =
        H₁ * (Matrix.trace (A * (cornerAt Kt (st.C.shore a) y * (cornerAt Kt (!st.C.shore a) x * B))) * H₂)) ∧
      st.frame.hostProd Kt κ ℓ = H₁ * (Matrix.trace (A * B) * H₂) := by
  have hwa := subdivide_white_a hu hp ha
  set b := st.S.right a with hbdef
  obtain ⟨P₀, Q₀, hB₀, -, -⟩ := subdivide_blacks_split hu hp ha
  have hmem : b ∈ st.blacks.flatten := by rw [hB₀]; exact List.mem_append_right _ List.mem_cons_self
  have hndB : st.blacks.flatten.Nodup := by
    have := hu.records.faceNodup
    simp only [List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  obtain ⟨Lb, hLb, hbL⟩ := List.mem_flatten.mp hmem
  obtain ⟨B₁, B₂, hBs⟩ := List.append_of_mem hLb
  have hnot := not_mem_of_flatten_nodup hndB hBs hbL
  have hbr : ∀ L ∈ st.blacks, ∀ z ∈ L, st.black (st.S.right z) = true := fun L hL z hz => by
    unfold OState.black
    have := st.C.colourAtFace z
    simp only [Equiv.Perm.mul_apply] at this
    rw [this]; exact (hu.records.blackCycle L hL).2 z hz
  have hnotA : ∀ L ∈ st.blacks, ∀ z ∈ L, z ≠ a := fun L hL z hz e => by
    have := (hu.records.blackCycle L hL).2 z hz
    rw [e, hwa] at this; cases this
  have hsub : ∀ L ∈ B₁ ++ B₂, L ∈ st.blacks := fun L hL => by
    rw [hBs]
    rcases List.mem_append.mp hL with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hold : ∀ L ∈ B₁ ++ B₂, ∀ x y : ℕ,
      Matrix.trace ((st.subdivide a cn).deco.hostWord Kt
          (Subdivide.insAfter (.inl b) [.inr 2, .inr 0] (L.map .inl)) (freshUpd cn κ x y) ℓ) =
        Matrix.trace (st.deco.hostWord Kt L κ ℓ) := fun L hL x y => by
    rw [Subdivide.insAfter_of_not_mem (by simpa using hnot L hL)]
    rw [subdivide_hostWord_inl hu hcf a (fun z hz => ⟨hnotA L (hsub L hL) z hz,
      fun e => hnot L hL (by rw [hbdef, ← e]; exact hz)⟩) (fun z hz => hbr L (hsub L hL) z hz)]
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hbL
  have hnd : (P ++ b :: Q).Nodup := hPQ ▸ (hu.records.blackCycle Lb hLb).1.nodup
  have hbPQ : b ∉ P ++ Q := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
  have hP : ∀ z ∈ P, z ≠ a ∧ z ≠ b := fun z hz =>
    ⟨hnotA Lb hLb z (by rw [hPQ]; exact List.mem_append_left _ hz),
      fun e => hbPQ (List.mem_append_left _ (e ▸ hz))⟩
  have hQ : ∀ z ∈ Q, z ≠ a ∧ z ≠ b := fun z hz =>
    ⟨hnotA Lb hLb z (by rw [hPQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)),
      fun e => hbPQ (List.mem_append_right _ (e ▸ hz))⟩
  have hinv : st.S.right b = a := st.C.pairInvolutive a
  set Fb := fringeMat Kt (st.fringes b) κ ℓ * cornerAt Kt (st.C.shore a) (κ (st.cname a)) with hFb
  have hwold : st.deco.hostWord Kt Lb κ ℓ = st.deco.hostWord Kt P κ ℓ * (Fb * st.deco.hostWord Kt Q κ ℓ) := by
    rw [hPQ, hostWord_append, hostWord_cons]
    show _ * (fringeMat Kt (st.fringes b) κ ℓ * cornerAt Kt (st.C.shore (st.S.right b))
      (κ (st.cname (st.S.right b))) * _) = _
    rw [hinv]
  have hwnew : ∀ x y : ℕ, (st.subdivide a cn).deco.hostWord Kt
      (Subdivide.insAfter (.inl b) [.inr 2, .inr 0] (Lb.map .inl)) (freshUpd cn κ x y) ℓ =
        st.deco.hostWord Kt P κ ℓ * (cornerAt Kt (st.C.shore a) y * (cornerAt Kt (!st.C.shore a) x *
          (Fb * st.deco.hostWord Kt Q κ ℓ))) := fun x y => by
    rw [hPQ, insAfter_split Sum.inl Subdivide.inl_injective hnd, hostWord_append, hostWord_cons,
      List.cons_append, List.cons_append, List.nil_append, hostWord_cons, hostWord_cons,
      subdivide_hostWord_inl hu hcf a hP (fun z hz => hbr Lb hLb z (by rw [hPQ]; exact List.mem_append_left _ hz)),
      subdivide_hostWord_inl hu hcf a hQ (fun z hz => hbr Lb hLb z (by
        rw [hPQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)))]
    have r₁ : (st.subdivide a cn).deco.right (.inl b) = .inr 3 := Subdivide.right_b st.C a
    have r₂ : (st.subdivide a cn).deco.right (.inr 2) = .inr 1 := by
      rw [subdivide_right_new]; simp [Subdivide.rightFun]
    have r₃ : (st.subdivide a cn).deco.right (.inr 0) = .inl a := by
      rw [subdivide_right_new]; simp [Subdivide.rightFun]
    have f₁ : (st.subdivide a cn).deco.fringes (.inl b) = [] := by
      simp [OState.deco, OState.subdivide, OState.subFringes, hbdef]
    have f₂ : (st.subdivide a cn).deco.fringes (.inr 2) = [] := by
      simp [OState.deco, OState.subdivide, OState.subFringes]
    have f₃ : (st.subdivide a cn).deco.fringes (.inr 0) = st.fringes b := by
      simp [OState.deco, OState.subdivide, OState.subFringes, hbdef]
    have s₁ : (st.subdivide a cn).deco.shore (.inr 3) = st.C.shore a := by
      show Subdivide.shore st.C a (.inr 3) = _; simp [Subdivide.shore]
    have s₂ : (st.subdivide a cn).deco.shore (.inr 1) = !st.C.shore a := by
      show Subdivide.shore st.C a (.inr 1) = _; simp [Subdivide.shore]
    have s₃ : (st.subdivide a cn).deco.shore (.inl a) = st.C.shore a := rfl
    have c₁ : (st.subdivide a cn).deco.cname (.inr 3) = cn + 1 := by
      show st.subCname cn (.inr 3) = _; simp [subCname]
    have c₂ : (st.subdivide a cn).deco.cname (.inr 1) = cn := by
      show st.subCname cn (.inr 1) = _; simp [subCname]
    have c₃ : (st.subdivide a cn).deco.cname (.inl a) = st.cname a := rfl
    rw [r₁, r₂, r₃, f₁, f₂, f₃, s₁, s₂, s₃, c₁, c₂, c₃, fringeMat_nil,
      fringeMat_congr_colours Kt (fun f hf => (hu.fringe_ok b f hf).1) κ, freshUpd_fst cn, freshUpd_snd cn,
      freshUpd_lt cn κ x y (hcf a (by unfold OState.black; rw [st.C.colour_at_next_vertex, hwa]; rfl)), hFb]
    simp only [one_mul, mul_assoc]
  refine ⟨(B₁.map fun L => Matrix.trace (st.deco.hostWord Kt L κ ℓ)).prod,
    (B₂.map fun L => Matrix.trace (st.deco.hostWord Kt L κ ℓ)).prod,
    st.deco.hostWord Kt P κ ℓ, Fb * st.deco.hostWord Kt Q κ ℓ, fun x y => ?_, ?_⟩
  · show ((st.blacks.map fun L => Subdivide.insAfter (Sum.inl b : D ⊕ Fin 4) [(Sum.inr 2 : D ⊕ Fin 4), Sum.inr 0]
        (L.map Sum.inl)).map fun L => Matrix.trace ((st.subdivide a cn).deco.hostWord Kt L (freshUpd cn κ x y) ℓ)).prod = _
    rw [hBs, List.map_map, List.map_append, List.map_cons, List.prod_append, List.prod_cons, Function.comp_apply,
      hwnew x y]
    congr 1
    · congr 1
      exact List.map_congr_left fun L hL => hold L (List.mem_append_left _ hL) x y
    · congr 1
      congr 1
      exact List.map_congr_left fun L hL => hold L (List.mem_append_right _ hL) x y
  · show (st.blacks.map fun L => Matrix.trace (st.deco.hostWord Kt L κ ℓ)).prod = _
    rw [hBs, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hwold]

include hu hp ha in
/-- The region maps after the subdivision. -/
theorem subdivide_regionProd (ℓ : ℕ → ℕ) : (st.subdivide a cn).frame.regionProd ℓ = st.frame.regionProd ℓ := by
  show ((st.whites.map fun w => (⟨Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (w.ds.map .inl), w.R⟩ :
      WRec (D ⊕ Fin 4))).map fun w => w.R ((itemLegs ((st.subdivide a cn).deco.reading w.ds)).map ℓ)).prod =
    (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  show w.R ((itemLegs ((st.subdivide a cn).deco.reading
    (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (w.ds.map .inl)))).map ℓ) = _
  rw [subdivide_reading_of_mem hu hp ha cn (List.mem_append_left _ (List.mem_map_of_mem hw))]

include hu hp ha in
/-- The outer content after the subdivision. -/
theorem subdivide_outerVal (κ κ' ℓ : ℕ → ℕ) :
    (st.subdivide a cn).frame.outerVal Kt κ' ℓ = st.frame.outerVal Kt κ ℓ := by
  show ((st.subdivide a cn).pieces.map fun P => pieceVal Kt P κ' ℓ).prod *
      st.outerMap ((itemLegs (st.subdivide a cn).frame.outerReading).map ℓ) =
    (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ)
  rw [subdivide_pieces hu hp ha cn, hp, subdivide_outerReading hu hp ha cn]
  rfl

include hu hcf hp ha in
/-- **The value of the subdivided state is the value of the state.** -/
theorem value_subdivide (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.subdivide a cn).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.value Frame.value
  show sumVars (fun _ => Kt.q) (st.corners ++ [cn, cn + 1])
      (fun κ => sumVars (st.frame.ldim Kt) st.legs (fun ℓ => (st.subdivide a cn).frame.integrand Kt κ ℓ) (fun _ => 0))
      (markBase m₁ m₂) =
    sumVars (fun _ => Kt.q) st.corners
      (fun κ => sumVars (st.frame.ldim Kt) st.legs (fun ℓ => st.frame.integrand Kt κ ℓ) (fun _ => 0))
      (markBase m₁ m₂)
  rw [sumVars_append]
  refine sumVars_congr _ _ _ _ _ fun κ => ?_
  simp only [sumVars]
  rw [Finset.sum_congr rfl fun x _ => (sumVars_fin_sum _ st.legs _ _).symm, (sumVars_fin_sum _ st.legs _ _).symm]
  refine sumVars_congr _ _ _ _ _ fun ℓ => ?_
  obtain ⟨H₁, H₂, A, B, hnew, hold⟩ := subdivide_hostProd hu hcf hp ha κ ℓ
  have hI : ∀ x y : Fin Kt.q, (st.subdivide a cn).frame.integrand Kt
      (Function.update (Function.update κ cn x.val) (cn + 1) y.val) ℓ =
      (st.frame.vertexProd Kt κ ℓ * H₁ * H₂ * st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ) *
        Matrix.trace (A * (cornerAt Kt (st.C.shore a) y.val * (cornerAt Kt (!st.C.shore a) x.val * B))) := by
    intro x y
    have e := hnew x.val y.val
    unfold OState.freshUpd at e
    unfold Frame.integrand
    rw [e, subdivide_regionProd hu hp ha, subdivide_outerVal hu hp ha κ]
    have ev := subdivide_vertexProd hu hcf a κ ℓ x.val y.val
    unfold OState.freshUpd at ev
    rw [ev]
    ring
  simp only [hI]
  rw [sum_corner_trace Kt laws.hadamard laws.q_ne]
  unfold Frame.integrand
  rw [hold]
  ring

end Value

end OState

end SymPlGH.Decision.Even.Open
