module

public import SymPlGH.Hardness.Sorted.CyclesExtractCode
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism

/-!
# The extraction codes are plane

See Lemma 27.12. The code of one query is the binary subdivision
of the flag map of `CyclesExtractFlags` (`codeIso`). Its faces are one
ring face per variable and the original faces, its components those of
the incidence code, so it satisfies the plane Euler equation whenever the
incidence code does (`extractionCode_isPlane`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Source
open SymPlGH.Source.Permutation

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hright : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)
  (j eqL isoL seedL : ℕ) (conL : ℕ → ℕ)

/-- The flag of each dart of the code: left darts are flags, right darts
are flags of the subdivision vertices. -/
def dartFlag : Fin (Ω.edgeCount * (2 * j + 4)) × Bool ≃
    Flag Ω.edgeCount j ⊕ Flag Ω.edgeCount j where
  toFun d := if d.2 then .inr ((flagEquiv _ j).symm d.1) else .inl ((flagEquiv _ j).symm d.1)
  invFun x := match x with
    | .inl f => (flagEquiv _ j f, false)
    | .inr f => (flagEquiv _ j f, true)
  left_inv d := by
    rcases d with ⟨x, _ | _⟩ <;> exact Prod.ext ((flagEquiv _ j).apply_symm_apply x) rfl
  right_inv x := by rcases x with f | f <;> simp

/-- The flag system with every edge subdivided once. -/
def subdividedSystem : PermutationSystem (Flag Ω.edgeCount j ⊕ Flag Ω.edgeCount j) :=
  BipartiteDegreeTwo.system (Equiv.refl _) (system (j := j) (nL Ω hleft) (nR Ω hright)).left
    (system (j := j) (nL Ω hleft) (nR Ω hright)).right

/-- The rotation of the code. -/
def codeRotation : Equiv.Perm (Fin (Ω.edgeCount * (2 * j + 4)) × Bool) :=
  (dartFlag Ω j).trans (((subdividedSystem Ω hleft hright j).left).trans (dartFlag Ω j).symm)

/-- The code rotation acts on left flag darts by the left map. -/
theorem codeRotation_left (x : Flag Ω.edgeCount j) :
    codeRotation Ω hleft hright j (flagEdge x, false) =
      (flagEdge (leftFun (nR Ω hright) x), false) := by
  have hx : flagEdge x = flagEquiv _ j x := rfl
  simp only [codeRotation, Equiv.trans_apply, dartFlag, Equiv.coe_fn_mk, Bool.false_eq_true,
    ite_false, hx, Equiv.symm_apply_apply, subdividedSystem, BipartiteDegreeTwo.system]
  rfl

/-- The code rotation acts on right flag darts by the right map. -/
theorem codeRotation_right (x : Flag Ω.edgeCount j) :
    codeRotation Ω hleft hright j (flagEdge x, true) =
      (flagEdge (rightFun (nL Ω hleft) x), true) := by
  have hx : flagEdge x = flagEquiv _ j x := rfl
  simp only [codeRotation, Equiv.trans_apply, dartFlag, Equiv.coe_fn_mk, ite_true, hx,
    Equiv.symm_apply_apply, subdividedSystem, BipartiteDegreeTwo.system]
  rfl

/-- The rotation of `Fin m` sends `k` to `(k + 1) mod m`. -/
theorem finRotate_val {m : ℕ} (k : Fin m) : (finRotate m k).val = (k.val + 1) % m := by
  cases m with
  | zero => exact k.elim0
  | succ m =>
    rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have : k.val < m := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega)]

/-- A row whose ports are `f 0, …, f (m-1)` matches a rotation that
advances `f` cyclically. -/
theorem rotation_row_of_ofFn {n : ℕ} (rot : Equiv.Perm (Fin n × Bool)) (b : Bool)
    (row : Row n) {m : ℕ} (f : Fin m → Fin n)
    (hports : row.ports = List.ofFn f)
    (hrot : ∀ k : Fin m, rot (f k, b) =
      (f ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩, b))
    (i : Fin row.ports.length) : rot (row.ports.get i, b) = (row.nextPort i, b) := by
  obtain ⟨label, ports⟩ := row
  simp only at hports
  subst hports
  have hnext : (⟨label, List.ofFn f⟩ : Row n).nextPort i = (List.ofFn f).get
      ⟨(i.val + 1) % (List.ofFn f).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl
  rw [hnext]
  simp only [List.get_ofFn]
  rw [hrot]
  congr 2
  apply Fin.ext
  simp

/-- The ports of a ring vertex row. -/
def ringF (e : Fin Ω.edgeCount) (k : Fin 3) : Fin (Ω.edgeCount * (2 * j + 4)) :=
  if k.val = 0 then flagEdge (.inr (e, some (iPos j)))
  else if k.val = 1 then flagEdge (.inr (e, none)) else flagEdge (.inl e)

/-- The ports of a seed row. -/
def seedF (e : Fin Ω.edgeCount) (t : Fin j) (k : Fin 2) : Fin (Ω.edgeCount * (2 * j + 4)) :=
  if k.val = 0 then flagEdge (.inr (e, some ⟨2 * t.val + 1, by omega⟩))
  else flagEdge (.inr (e, some ⟨2 * t.val + 2, by omega⟩))

/-- The ports of a ring edge row. -/
def strandF (e : Fin Ω.edgeCount) (k : Fin 2) : Fin (Ω.edgeCount * (2 * j + 4)) :=
  if k.val = 0 then flagEdge (.inl e) else flagEdge (.inr ((nL Ω hleft).symm e, none))

/-- The ports of a chain edge row. -/
def chainF (e : Fin Ω.edgeCount) (t : Fin (j + 1)) (k : Fin 2) : Fin (Ω.edgeCount * (2 * j + 4)) :=
  if k.val = 0 then flagEdge (.inr (e, some ⟨2 * t.val, by omega⟩))
  else flagEdge (.inr (e, some ⟨2 * t.val + 1, by omega⟩))

/-- **The rotation matches the rows of the code.** -/
theorem codeRotation_matches :
    RotationMatches (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j) := by
  constructor
  · show ∀ row ∈ ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++ isoRows Ω j isoL,
      ∀ i : Fin row.ports.length, codeRotation Ω hleft hright j
        (row.ports.get i, false) = (row.nextPort i, false)
    intro row hrow i
    rcases List.mem_append.mp hrow with hrow | hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · rw [ringRows] at hrow
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hrow
      refine rotation_row_of_ofFn _ false _ (ringF Ω j e)
        (by simp [List.ofFn_succ, ringF]) (fun k => ?_) i
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · simp [ringF, codeRotation_left, leftFun, chainLeft, iPos]
      · simp [ringF, codeRotation_left, leftFun]
      · simp [ringF, codeRotation_left, leftFun]
      · omega
    · rw [conRows] at hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      refine rotation_row_of_ofFn _ false _
        (fun t : Fin (Ω.right.get k).ports.length =>
          flagEdge (Sum.inr ((Ω.right.get k).ports.get t, some (qPos j))))
        (by rw [← List.ofFn_getElem_eq_map]; rfl) (fun t => ?_) i
      rw [codeRotation_left]
      have hn := nR_edgeAt Ω hright ⟨k, t⟩
      rw [edgeAt_rotateRowPorts] at hn
      change (flagEdge (chainLeft (nR Ω hright) ((Ω.right.get k).ports.get t, qPos j)), false) = _
      simp only [chainLeft, qPos, show ¬ (2 * j + 1 = 0) by omega, ite_false, ite_true]
      rw [show nR Ω hright ((Ω.right.get k).ports.get t) = (Ω.right.get k).nextPort t from hn]
      rfl
    · rw [seedRows, List.mem_flatMap] at hrow
      obtain ⟨e, -, he⟩ := hrow
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
      refine rotation_row_of_ofFn _ false _ (seedF Ω j e t)
        (by simp [List.ofFn_succ, seedF, seedRow]) (fun k => ?_) i
      rcases k with ⟨_ | _ | k, hk⟩
      · simp only [seedF, Nat.zero_add, Nat.one_mod, show ¬ (1 = 0) by omega,
          ↓reduceIte]
        rw [codeRotation_left]
        simp only [leftFun, chainLeft, show ¬ (2 * t.val + 1 = 0) by omega,
          show ¬ (2 * t.val + 1 = 2 * j + 1) by omega, ↓reduceIte]
        congr 3
        simp only [Prod.mk.injEq, Option.some.injEq, true_and]
        apply Fin.ext
        rw [seedSwap_val]
        simp only
        split_ifs <;> omega
      · simp only [seedF, show (0 + 1 + 1) % 2 = 0 by rfl, show ¬ (0 + 1 = 0) by omega,
          ↓reduceIte]
        rw [codeRotation_left]
        simp only [leftFun, chainLeft, show ¬ (2 * t.val + 2 = 0) by omega,
          show ¬ (2 * t.val + 2 = 2 * j + 1) by omega, ↓reduceIte]
        congr 3
        simp only [Prod.mk.injEq, Option.some.injEq, true_and]
        apply Fin.ext
        rw [seedSwap_val]
        simp only
        split_ifs <;> omega
      · omega
    · rw [isoRows, List.mem_map] at hrow
      obtain ⟨r, -, rfl⟩ := hrow
      exact i.elim0
  · show ∀ row ∈ strandRows Ω hleft j ++ chainRows Ω j,
      ∀ i : Fin row.ports.length, codeRotation Ω hleft hright j
        (row.ports.get i, true) = (row.nextPort i, true)
    intro row hrow i
    rcases List.mem_append.mp hrow with hrow | hrow
    · rw [strandRows] at hrow
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hrow
      refine rotation_row_of_ofFn _ true _ (strandF Ω hleft j e)
        (by simp [List.ofFn_succ, strandF]) (fun k => ?_) i
      rcases k with ⟨_ | _ | k, hk⟩
      · simp [strandF, codeRotation_right, rightFun]
      · simp [strandF, codeRotation_right, rightFun]
      · omega
    · rw [chainRows, List.mem_flatMap] at hrow
      obtain ⟨e, -, he⟩ := hrow
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
      refine rotation_row_of_ofFn _ true _ (chainF Ω j e t)
        (by simp [List.ofFn_succ, chainF, chainRow]) (fun k => ?_) i
      rcases k with ⟨_ | _ | k, hk⟩
      · simp only [chainF, Nat.zero_add, Nat.one_mod, show ¬ (1 = 0) by omega,
          ↓reduceIte]
        rw [codeRotation_right]
        simp only [rightFun]
        congr 3
        simp only [Prod.mk.injEq, Option.some.injEq, true_and]
        apply Fin.ext
        rw [chainMate_val]
        simp only
        split_ifs <;> omega
      · simp only [chainF, show (0 + 1 + 1) % 2 = 0 by rfl, show ¬ (0 + 1 = 0) by omega,
          ↓reduceIte]
        rw [codeRotation_right]
        simp only [rightFun]
        congr 3
        simp only [Prod.mk.injEq, Option.some.injEq, true_and]
        apply Fin.ext
        rw [chainMate_val]
        simp only
        split_ifs <;> omega
      · omega

/-- The code is the binary subdivision of the flag map. -/
def codeIso : PermutationSystem.Isomorphism
    (rawPermutationSystem (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j))
    (subdividedSystem Ω hleft hright j) where
  pointEquiv := dartFlag Ω j
  left_commutes := by
    intro d
    exact Equiv.apply_symm_apply _ _
  right_commutes := by
    rintro ⟨x, _ | _⟩ <;> rfl

/-! ### The Euler equation -/

/-- The left rotation has one orbit per nonempty variable row. -/
theorem orbitCount_nL :
    Permutation.orbitCount (nL Ω hleft) = (Ω.left.filter fun row => !row.ports.isEmpty).length := by
  rw [← orbitCount_rotateRowPorts]
  symm
  refine Permutation.orbitCount_conj_equiv (sidePortEquiv Ω.left hleft) (fun p => ?_)
  exact (nL_edgeAt Ω hleft p).symm

/-- The number of faces of the extraction code is the number of orbits of the left rotation plus
    the number of faces of the original map. -/
theorem face_extractionCode :
    Permutation.orbitCount (((rawPermutationSystem (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j)).left * (rawPermutationSystem _
      (codeRotation Ω hleft hright j)).right)) =
      Permutation.orbitCount (nL Ω hleft) +
        Permutation.orbitCount (origFace (nL Ω hleft) (nR Ω hright)) := by
  let iso := codeIso Ω hleft hright j eqL isoL seedL conL
  rw [Permutation.orbitCount_conj_equiv iso.pointEquiv iso.product_commutes]
  rw [subdividedSystem, BipartiteDegreeTwo.faceOrbitCount_eq]
  have hc : BipartiteDegreeTwo.compressedSystem (Equiv.refl _)
      (system (j := j) (nL Ω hleft) (nR Ω hright)).left
      (system (j := j) (nL Ω hleft) (nR Ω hright)).right = system (nL Ω hleft) (nR Ω hright) := by
    apply PermutationSystem.ext
    · rfl
    · ext x; rfl
  rw [hc, face_orbitCount]

/-- The extraction code has as many components as the original map. -/
theorem component_extractionCode :
    (rawPermutationSystem (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j)).componentCount =
      (origSystem (nL Ω hleft) (nR Ω hright)).componentCount := by
  rw [(codeIso Ω hleft hright j eqL isoL seedL conL).componentCount_eq, subdividedSystem,
    BipartiteDegreeTwo.componentCount_eq]
  have hc : BipartiteDegreeTwo.compressedSystem (Equiv.refl _)
      (system (j := j) (nL Ω hleft) (nR Ω hright)).left
      (system (j := j) (nL Ω hleft) (nR Ω hright)).right = system (nL Ω hleft) (nR Ω hright) := by
    apply PermutationSystem.ext
    · rfl
    · ext x; rfl
  rw [hc, componentCount_eq]

/-- If every row has a port, all rows are nonempty. -/
theorem filter_ne_length_of_all {n : ℕ} (rows : List (Row n)) (h : ∀ r ∈ rows, r.ports ≠ []) :
    (rows.filter fun row => !row.ports.isEmpty).length = rows.length := by
  rw [List.filter_eq_self.mpr]
  intro r hr
  simpa [List.isEmpty_iff] using h r hr

/-- If no row has a port, no row is nonempty. -/
theorem filter_ne_length_of_none {n : ℕ} (rows : List (Row n)) (h : ∀ r ∈ rows, r.ports = []) :
    (rows.filter fun row => !row.ports.isEmpty).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr
  simp [h r hr]

/-- The extraction code has `E + r + E j + E + E (j + 1)` active vertices, where `E` is the edge
    count and `r` the number of nonempty constraint rows. -/
theorem activeVertexCount_extractionCode :
    activeVertexCount (extractionCode Ω hleft j eqL isoL seedL conL) =
      Ω.edgeCount + (Ω.right.filter fun row => !row.ports.isEmpty).length + Ω.edgeCount * j +
        Ω.edgeCount + Ω.edgeCount * (j + 1) := by
  have hring := filter_ne_length_of_all (ringRows Ω j eqL) (by
    intro r hr; rw [ringRows] at hr; obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr; simp)
  have hseed := filter_ne_length_of_all (seedRows Ω j seedL) (by
    intro r hr; rw [seedRows, List.mem_flatMap] at hr
    obtain ⟨e, -, he⟩ := hr; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he; simp [seedRow])
  have hiso := filter_ne_length_of_none (isoRows Ω j isoL) (by
    intro r hr; rw [isoRows, List.mem_map] at hr; obtain ⟨_, -, rfl⟩ := hr; rfl)
  have hstrand := filter_ne_length_of_all (strandRows Ω hleft j) (by
    intro r hr; rw [strandRows] at hr; obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr; simp)
  have hchain := filter_ne_length_of_all (chainRows Ω j) (by
    intro r hr; rw [chainRows, List.mem_flatMap] at hr
    obtain ⟨e, -, he⟩ := hr; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he; simp [chainRow])
  have hcon : ((conRows Ω j conL).filter fun row => !row.ports.isEmpty).length =
      (Ω.right.filter fun row => !row.ports.isEmpty).length := by
    rw [conRows, List.filter_map, List.length_map]
    congr 2
    funext r
    simp
  have hseedLen : (seedRows Ω j seedL).length = Ω.edgeCount * j := by
    simp [seedRows, List.length_flatMap, List.sum_replicate, List.map_const']
  have hchainLen : (chainRows Ω j).length = Ω.edgeCount * (j + 1) := by
    simp [chainRows, List.length_flatMap, List.sum_replicate, List.map_const']
  have hdef : activeVertexCount (extractionCode Ω hleft j eqL isoL seedL conL) =
      ((ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++ isoRows Ω j isoL).filter
        fun row => !row.ports.isEmpty).length +
      ((strandRows Ω hleft j ++ chainRows Ω j).filter fun row => !row.ports.isEmpty).length := rfl
  rw [hdef]
  simp only [List.filter_append, List.length_append]
  rw [hring, hcon, hseed, hiso, hstrand, hchain, hseedLen, hchainLen]
  simp only [ringRows, strandRows, List.length_ofFn]
  omega

include hright in
/-- **The extraction codes are plane.** -/
theorem extractionCode_isPlane (hplane : Ω.IsPlane) :
    (extractionCode Ω hleft j eqL isoL seedL conL).IsPlane := by
  obtain ⟨ρ, hρ, heuler⟩ := hplane
  have hρ' := rotation_eq_origRot Ω hleft hright ρ hρ
  subst hρ'
  refine ⟨codeRotation Ω hleft hright j, codeRotation_matches Ω hleft hright j eqL isoL seedL conL, ?_⟩
  have hfaceC : orbitCount (extractionCode Ω hleft j eqL isoL seedL conL)
      (facePerm _ (codeRotation Ω hleft hright j)) =
      Permutation.orbitCount (nL Ω hleft) +
        Permutation.orbitCount (origFace (nL Ω hleft) (nR Ω hright)) := by
    rw [rawOrbitCount_eq, ← face_extractionCode]
    rfl
  have hcompC : componentCount (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j) = (origSystem (nL Ω hleft) (nR Ω hright)).componentCount := by
    exact (rawPermutationSystem_componentCount (extractionCode Ω hleft j eqL isoL seedL conL)
      (codeRotation Ω hleft hright j)).symm.trans
      (component_extractionCode Ω hleft hright j eqL isoL seedL conL)
  have hfaceΩ : orbitCount Ω (facePerm Ω (origRot (nL Ω hleft) (nR Ω hright))) =
      Permutation.orbitCount (origFace (nL Ω hleft) (nR Ω hright)) := by
    rw [rawOrbitCount_eq]
    congr 1
    ext ⟨e, _ | _⟩ <;> simp [facePerm, origFace, origRot, flipPerm, flipDart]
  have hcompΩ : componentCount Ω (origRot (nL Ω hleft) (nR Ω hright)) =
      (origSystem (nL Ω hleft) (nR Ω hright)).componentCount := by
    rw [← rawPermutationSystem_componentCount]
    rfl
  rw [hfaceΩ, hcompΩ] at heuler
  rw [hfaceC, hcompC, activeVertexCount_extractionCode, orbitCount_nL]
  have hact : activeVertexCount Ω = (Ω.left.filter fun row => !row.ports.isEmpty).length +
      (Ω.right.filter fun row => !row.ports.isEmpty).length := rfl
  rw [hact] at heuler
  change (_ : ℤ) - ((Ω.edgeCount * (2 * j + 4) : ℕ) : ℤ) + _ = _
  push_cast at heuler ⊢
  linarith

end SymPlGH.Hardness.Sorted.Cycles.Extract
