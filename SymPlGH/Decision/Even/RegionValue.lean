module

public import SymPlGH.Decision.Even.OpenClosure
public import SymPlGH.Even.Direct.RecordMemberAnchored

/-!
# The value of a plane region is a plane map of its contour word

Theorem 42.1: every region gives an allowed map from the ordered contour word to the
unit, the old content supplying an allowed state `b` on the inputs at that boundary by planar
composition. A region `R` of nodes of a drawing, with internal ribbons `I` and boundary ribbons
read by one closing node `apex` (its ports in rotation order), is plane when the drawing
`R ++ [apex]` is a well-formed drawing with a planar map.

`regionValue_mem`: if every node of `R`, read as a function of its port list (`nodeFun`), is a plane
map of its word, then the value of the region (`regionValue`, the contraction over `I`) is a plane
map `U` of the dual of the word of the closing node, read at the reversed colours of the closing
node. The proof closes the region by a generic state `Ψ` at the closing node (`OpenClass`), places the
closed value in the open class by `Macro.planarClass_nodeStates_of_labels`, and reads off `U` with
`Ψ` an indicator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner PlaneMaps

section Closed

variable {dim : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {S : PlaneMaps dim K} {word : ℕ → Word} {X : Word}

/-- For `d ≥ 2`, `2^d ≠ 2` in a field of characteristic zero. -/
theorem two_pow_ne_two {d : ℕ} (hd : 2 ≤ d) : (2 : K) ^ d ≠ 2 := by
  intro h
  have h' : ((2 ^ d : ℕ) : K) = ((2 : ℕ) : K) := by push_cast; exact h
  have := Nat.cast_injective h'
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- **On the empty word a state linear in `Ψ` is `Σ_x Ψ(x) U(x)` with `U` a plane map of the
virtual word**: the crossing strands close by one cap. -/
theorem OpenClass.closed {F : (ℕ → List ℕ) → (List ℕ → K) → K} (h : OpenClass S word X [] F)
    (lin : ∀ c (s : K) Ψ, F c (s • Ψ) = s * F c Ψ) :
    ∃ U, S.mem X U ∧ ∀ c Ψ, F c Ψ = sumOver dim X fun x => Ψ x * U x := by
  have v0 : ∀ c : ℕ → List ℕ, ValidOn dim word c [] := fun _ _ hp => absurd hp List.not_mem_nil
  obtain ⟨_, ⟨t, _, hF⟩ | ⟨Z, u, hu, hF⟩ | ⟨d, hd, hF⟩⟩ := h
  · refine ⟨fun _ => 0, S.zero X, fun c Ψ => ?_⟩
    rw [sumOver_mul_zero]
    have h0 := lin c 0 Ψ
    rw [hF c (v0 c), hF c (v0 c), zero_mul] at h0
    rw [hF c (v0 c), h0]
  · refine ⟨_, S.ext (S.cast (S.cap (u := X) (Y := Z) (v := []) (S.cast hu (by simp))) (by simp))
      (t' := fun x => sumOver dim Z fun z => u (x ++ z ++ z.reverse)) fun l hl => ?_, fun c Ψ => ?_⟩
    · have hl' : l.length = X.length := hl.length_eq.symm
      rw [List.take_of_length_le (le_of_eq hl'), List.drop_of_length_le (le_of_eq hl')]
      simp
    · rw [hF c (v0 c)]
      simp
  · refine ⟨fun _ => 0, S.zero X, fun c Ψ => ?_⟩
    rw [sumOver_mul_zero]
    have e := hF c (v0 c) 2 Ψ
    rw [lin] at e
    have : ((2 : K) ^ d - 2) * F c Ψ = 0 := by rw [sub_mul, ← e]; ring
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd (sub_eq_zero.mp h2) (two_pow_ne_two hd)
    · exact h2

end Closed

section Nodes

variable {dim : ℕ → ℕ} {K : Type} [CommRing K] {S : PlaneMaps dim K} {word : ℕ → Word} {X : Word}

/-- The colours of a port list depend only on the assignment at its ports. -/
theorem portsColour_congr {c c' : ℕ → List ℕ} {w : List (ℕ × Bool)} (h : ∀ p ∈ w, c p.1 = c' p.1) :
    portsColour c w = portsColour c' w := by
  unfold portsColour
  exact List.flatMap_congr fun p hp => by simp only [portColour, h p hp]

/-- A node of the region, read as a plane map of its ports, is in the open class (degree zero). -/
theorem OpenClass.node (w : List (ℕ × Bool)) (t : List ℕ → K) (ht : S.mem (portsWord word w) t) :
    OpenClass S word X w fun c _ => t (portsColour c w) :=
  ⟨fun c c' h => by simp only [portsColour_congr h], Or.inl ⟨t, ht, fun _ _ _ => rfl⟩⟩

/-- **The closing node is in the open class** (degree one): the generic state `Ψ` read at the
reversed colours of its ports is `Σ_x Ψ(x) cup(x, colours)`. -/
theorem OpenClass.apex (a : List (ℕ × Bool)) :
    OpenClass S word (WordNode.dualWord (portsWord word a)) a fun c Ψ => Ψ (portsColour c a).reverse := by
  refine ⟨fun c c' h => by simp only [portsColour_congr h], Or.inr (Or.inl ⟨[], _,
    S.cast (S.cup (WordNode.dualWord (portsWord word a))) (by rw [dualWord_twice]; simp [show WordNode.dualWord ([] : Word) = [] from rfl]),
    fun c hc Ψ => ?_⟩)⟩
  have vw := valid_portsColour hc
  have vr := valid_dualWord_reverse vw
  dsimp only
  rw [← MagicBlocks.sumOver_delta dim (WordNode.dualWord (portsWord word a)) _ vr Ψ]
  refine sumOver_congr dim _ fun x vx => ?_
  have hx : x.length = (WordNode.dualWord (portsWord word a)).length := vx.length_eq.symm
  simp only [sumOver, List.append_nil, List.reverse_nil]
  rw [List.drop_left' hx, List.take_left' hx]
  by_cases e : (portsColour c a).reverse = x
  · subst e; simp
  · have e' : ¬portsColour c a = x.reverse := fun h' => e (by rw [h', List.reverse_reverse])
    simp [e, e']

end Nodes

section Lists

variable {α M : Type} [CommMonoid M]

/-- A product over the entries of `R ++ [a]` is the product over `R` times the factor at `a`. -/
theorem prod_getElem_append_single (L R : List α) (a : α) (hL : L = R ++ [a]) (G : ℕ → α → M) :
    ∏ n : Fin L.length, G n L[n] = (R.mapIdx G).prod * G R.length a := by
  subst hL
  rw [← List.prod_ofFn, show (List.ofFn fun n : Fin (R ++ [a]).length => G n (R ++ [a])[n]) =
    (R ++ [a]).mapIdx G from (List.mapIdx_eq_ofFn _ G).symm, List.mapIdx_append_one, List.prod_append,
    List.prod_singleton]

omit [CommMonoid M] in
/-- An indexed map whose function ignores the index on the list is a plain map. -/
theorem mapIdx_eq_map_of (R : List α) (G : ℕ → α → M) (g : α → M) (h : ∀ i < R.length, ∀ v, G i v = g v) :
    R.mapIdx G = R.map g := by
  rw [List.mapIdx_eq_ofFn, ← List.ofFn_getElem_eq_map]
  congr 1; funext i
  exact h i i.isLt _

/-- An entry of `R ++ [a]` before the last is a member of `R`. -/
theorem getElem_mem_left (L R : List α) (a : α) (hL : L = R ++ [a]) (i : ℕ) (hi : i < L.length)
    (hiR : i < R.length) : L[i] ∈ R := by
  subst hL; rw [List.getElem_append_left hiR]; exact List.getElem_mem _

/-- The entry of `R ++ [a]` at the last index is `a`. -/
theorem getElem_eq_last (L R : List α) (a : α) (hL : L = R ++ [a]) (i : ℕ) (hi : i < L.length)
    (hiR : ¬i < R.length) : L[i] = a := by
  subst hL
  have : i = R.length := by simp at hi; omega
  subst this
  simp

end Lists

section Region

variable {K : Type} [Field K] (A : Alphabet K)

/-- A node of a drawing read as a function of the concatenated index lists of its ports. -/
def nodeFun (ws : WordProgram) (word : ℕ → Word) (v : MacroVertex) (l : List ℕ) : K :=
  match v.1 with
  | .inl label => A.coupon label [] (v.2.flatMap (portWord word)) l []
  | .inr recipe => recipe.eval A ws l []

/-- The vertex tensor at an assignment is the node function at the colours of its ports. -/
theorem vertexTensor_eq_nodeFun (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (v : MacroVertex) :
    vertexTensor A ws word c v = nodeFun A ws word v (portsColour c v.2) := by
  unfold vertexTensor nodeFun portsColour
  rfl

/-- The value of a region reads its boundary ribbons only. -/
theorem regionValue_congr (ws : WordProgram) (word : ℕ → Word) (I : List ℕ) (R : List MacroVertex)
    (c c' : ℕ → List ℕ) (h : ∀ v ∈ R, ∀ p ∈ v.2, p.1 ∈ I ∨ c p.1 = c' p.1) :
    regionValue A ws word I R c = regionValue A ws word I R c' := by
  unfold regionValue
  induction I generalizing c c' with
  | nil =>
    simp only [sumCol]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    rw [vertexTensor_eq_nodeFun, vertexTensor_eq_nodeFun,
      portsColour_congr fun p hp => (h v hv p hp).resolve_left List.not_mem_nil]
  | cons e I ih =>
    simp only [sumCol]
    congr 1; funext l
    refine ih _ _ fun v hv p hp => ?_
    by_cases hpe : p.1 = e
    · right; simp [hpe]
    · rcases h v hv p hp with hI | hc
      · exact Or.inl ((List.mem_cons.mp hI).resolve_left hpe)
      · right; simp [Function.update_of_ne hpe, hc]

end Region

section Delta

variable {dim : ℕ → ℕ} {K : Type} [CommRing K] {word : ℕ → Word}

/-- Equal colours at a port come from equal assignments at its edge. -/
theorem portColour_inj {c c' : ℕ → List ℕ} {p : ℕ × Bool} (h : portColour c p = portColour c' p) :
    c p.1 = c' p.1 := by
  unfold portColour at h
  split at h
  · exact List.reverse_injective h
  · exact h

/-- Two valid assignments with equal port colours agree at every port. -/
theorem portsColour_eq_of_valid {c c' : ℕ → List ℕ} {a : List (ℕ × Bool)} (hc : ValidOn dim word c a)
    (hc' : ValidOn dim word c' a) (h : portsColour c a = portsColour c' a) : ∀ p ∈ a, c p.1 = c' p.1 := by
  induction a with
  | nil => exact fun p hp => absurd hp List.not_mem_nil
  | cons q a ih =>
    simp only [portsColour_cons'] at h
    have l1 := (valid_portColour (hc q List.mem_cons_self)).length_eq
    have l2 := (valid_portColour (hc' q List.mem_cons_self)).length_eq
    obtain ⟨hq, ha⟩ := List.append_inj h (l1.symm.trans l2)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact portColour_inj hq
    · exact ih (fun r hr => hc r (List.mem_cons_of_mem q hr)) (fun r hr => hc' r (List.mem_cons_of_mem q hr))
        ha p hp

/-- **Summing an indicator of one assignment of the summed ribbons.** -/
theorem sumCol_delta (B : List ℕ) (hB : B.Nodup) (c₀ : ℕ → List ℕ) (v₀ : ∀ e ∈ B, Valid dim (word e) (c₀ e))
    (G : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    ∃ c₁ : ℕ → List ℕ, (∀ e ∈ B, c₁ e = c₀ e) ∧ (∀ e ∉ B, c₁ e = c e) ∧
      sumCol dim word B (fun c' => (if ∀ e ∈ B, c' e = c₀ e then 1 else 0) * G c') c = G c₁ := by
  induction B generalizing c with
  | nil => exact ⟨c, fun e he => absurd he List.not_mem_nil, fun _ _ => rfl, by simp [sumCol]⟩
  | cons e B ih =>
    obtain ⟨heB, hB'⟩ := List.nodup_cons.mp hB
    obtain ⟨c₁, h1, h2, h3⟩ := ih hB' (fun e' he' => v₀ e' (List.mem_cons_of_mem e he'))
      (Function.update c e (c₀ e))
    refine ⟨c₁, fun e' he' => ?_, fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · rw [h2 _ heB, Function.update_self]
      · exact h1 e' he'
    · rw [h2 e' fun h => he' (List.mem_cons_of_mem e h),
        Function.update_of_ne fun h => he' (by rw [h]; exact List.mem_cons_self)]
    · simp only [sumCol]
      rw [← h3]
      refine Eq.trans ?_ (MagicBlocks.sumOver_delta dim (word e) (c₀ e) (v₀ e List.mem_cons_self)
        (fun l => sumCol dim word B (fun c' => (if ∀ e ∈ B, c' e = c₀ e then 1 else 0) * G c')
          (Function.update c e l)))
      refine sumOver_congr dim _ fun l _ => ?_
      rw [← sumCol_mul_left dim word B (fun _ => if c₀ e = l then (1 : K) else 0) _
        (fun _ _ _ _ => rfl)]
      by_cases hl : c₀ e = l
      · subst hl
        refine sumCol_congr dim word B hB' _ _ _ fun c' _ off => ?_
        have ce : c' e = c₀ e := by rw [off e heB, Function.update_self]
        simp only [List.mem_cons, forall_eq_or_imp, ce, true_and, ite_true, one_mul]
      · refine sumCol_congr dim word B hB' _ _ _ fun c' _ off => ?_
        have ce : c' e = l := by rw [off e heB, Function.update_self]
        have : ¬(c' e = c₀ e ∧ ∀ e' ∈ B, c' e' = c₀ e') := fun h' => hl (ce ▸ h'.1).symm
        simp only [List.mem_cons, forall_eq_or_imp, this, hl, ite_false, zero_mul]

end Delta

section Main

variable {K : Type} [Field K] [CharZero K] (A : Alphabet K)

omit [CharZero K] in
/-- The closed value of a region with a generic state `Ψ` at its closing node. -/
theorem closedValue_eq (m : Macro) (R : List MacroVertex) (apex : MacroVertex) (hm : m.2.2 = R ++ [apex])
    (I : List ℕ) (hI : m.ribbonNames.Perm (apex.2.map Prod.fst ++ I)) (well : m.WellFormed)
    (Ψ : List ℕ → K) :
    sumCol A.dim (macroWord m) (m.2.1.map Prod.fst)
        (fun c => ∏ n : Fin m.2.2.length,
          (if n.val < R.length then (fun _ => nodeFun A m.1 (macroWord m) m.2.2[n]
              (m.2.2[n].2.flatMap (portColour c)))
            else (fun Ψ' : List ℕ → K => Ψ' (m.2.2[n].2.flatMap (portColour c)).reverse))) (fun _ => []) Ψ =
      sumCol A.dim (macroWord m) (apex.2.map Prod.fst)
        (fun c => Ψ (portsColour c apex.2).reverse * regionValue A m.1 (macroWord m) I R c) (fun _ => []) := by
  have nd : (apex.2.map Prod.fst ++ I).Nodup := hI.nodup_iff.mp well.names
  rw [sumCol_apply, sumCol_perm A.dim (macroWord m) hI well.names, sumCol_append]
  refine sumCol_congr A.dim (macroWord m) _ (List.nodup_append.mp nd).1 _ _ _ fun c _ _ => ?_
  have prodEq : ∀ c' : ℕ → List ℕ, (∏ n : Fin m.2.2.length,
      (if n.val < R.length then (fun _ => nodeFun A m.1 (macroWord m) m.2.2[n]
          (m.2.2[n].2.flatMap (portColour c')))
        else (fun Ψ' : List ℕ → K => Ψ' (m.2.2[n].2.flatMap (portColour c')).reverse))) Ψ =
      Ψ (portsColour c' apex.2).reverse * (R.map (vertexTensor A m.1 (macroWord m) c')).prod := by
    intro c'
    rw [Finset.prod_apply]
    rw [prod_getElem_append_single m.2.2 R apex hm (fun i v => (if i < R.length then
      (fun _ => nodeFun A m.1 (macroWord m) v (v.2.flatMap (portColour c')))
      else (fun Ψ' : List ℕ → K => Ψ' (v.2.flatMap (portColour c')).reverse)) Ψ)]
    rw [mapIdx_eq_map_of R _ (fun v => vertexTensor A m.1 (macroWord m) c' v) fun i hi v => by
      simp only [hi, ite_true]; rw [vertexTensor_eq_nodeFun]; rfl]
    simp only [lt_irrefl, ite_false]
    rw [mul_comm]; rfl
  simp only [prodEq]
  rw [sumCol_mul_left]
  · rfl
  · intro c' e l he
    rw [portsColour_update l]
    intro hmem
    exact List.disjoint_of_nodup_append nd hmem he

omit [CharZero K] in
/-- The closed value is linear in the outer state. -/
theorem closedValue_linear (m : Macro) (R : List MacroVertex) (apex : MacroVertex) (I : List ℕ) (s : K)
    (Ψ : List ℕ → K) :
    sumCol A.dim (macroWord m) (apex.2.map Prod.fst)
        (fun c => (s • Ψ) (portsColour c apex.2).reverse * regionValue A m.1 (macroWord m) I R c) (fun _ => []) =
      s * sumCol A.dim (macroWord m) (apex.2.map Prod.fst)
        (fun c => Ψ (portsColour c apex.2).reverse * regionValue A m.1 (macroWord m) I R c) (fun _ => []) := by
  rw [← sumCol_mul_left A.dim (macroWord m) _ (fun _ => s) _ (fun _ _ _ _ => rfl)]
  congr 1; funext c
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The value of a plane region is a plane map of its contour word** (Theorem 42.1: the old content
supplies an allowed state `b` on the inputs at that boundary by planar composition). For a
well-formed drawing `R ++ [apex]` with a planar map whose two ends of every ribbon carry opposite
orientations, with internal ribbons `I` (the ribbons not read by the closing node `apex`), if every
node of `R` is a plane map of its word, then there is a plane map `U` of the dual of the word of
`apex` whose value at the reversed colours of `apex` is the value of the region. -/
theorem regionValue_mem (S : PlaneMaps A.dim K) (m : Macro) (well : m.WellFormed) (plane : m.toMap.IsPlanar)
    (opposite : ∀ a, (m.dartPort (m.toMap.pairing a)).2 = !(m.dartPort a).2)
    (R : List MacroVertex) (apex : MacroVertex) (hm : m.2.2 = R ++ [apex]) (I : List ℕ)
    (hI : m.ribbonNames.Perm (apex.2.map Prod.fst ++ I))
    (nodes : ∀ v ∈ R, S.mem (portsWord (macroWord m) v.2) (nodeFun A m.1 (macroWord m) v)) :
    ∃ U, S.mem (WordNode.dualWord (portsWord (macroWord m) apex.2)) U ∧
      ∀ c, ValidOn A.dim (macroWord m) c apex.2 →
        regionValue A m.1 (macroWord m) I R c = U (portsColour c apex.2).reverse := by
  have nd : (apex.2.map Prod.fst ++ I).Nodup := hI.nodup_iff.mp well.names
  have key := m.planarClass_nodeStates_of_labels A.dim well plane (RibbonPaired m.ribbonNames)
    (m.networkLabels_ribbon well opposite) (OpenClass S (macroWord m) (WordNode.dualWord (portsWord (macroWord m) apex.2))) (openPlanarClass m.ribbonNames)
    (fun n l => if n.val < R.length then (fun _ => nodeFun A m.1 (macroWord m) m.2.2[n] l)
      else (fun Ψ' : List ℕ → K => Ψ' l.reverse)) (fun n => by
      by_cases hn : n.val < R.length
      · simp only [hn, ite_true]
        exact OpenClass.node _ _ (nodes _ (getElem_mem_left m.2.2 R apex hm n n.isLt hn))
      · simp only [hn, ite_false]
        rw [show m.2.2[n] = apex by
          rw [Fin.getElem_fin]; exact getElem_eq_last m.2.2 R apex hm n n.isLt hn]
        exact OpenClass.apex apex.2)
  obtain ⟨U, hU, hV⟩ := OpenClass.closed key fun c s Ψ => by
    rw [closedValue_eq A m R apex hm I hI well, closedValue_eq A m R apex hm I hI well,
      closedValue_linear]
  refine ⟨U, hU, fun c₀ v₀ => ?_⟩
  have vB : ∀ e ∈ apex.2.map Prod.fst, Valid A.dim (macroWord m e) (c₀ e) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact v₀ p hp
  set x₀ := (portsColour c₀ apex.2).reverse with hx₀
  have vx₀ : Valid A.dim (WordNode.dualWord (portsWord (macroWord m) apex.2)) x₀ := valid_dualWord_reverse (valid_portsColour v₀)
  have e1 := hV (fun _ => []) (fun x => if x₀ = x then 1 else 0)
  rw [closedValue_eq A m R apex hm I hI well, MagicBlocks.sumOver_delta A.dim (WordNode.dualWord (portsWord (macroWord m) apex.2)) x₀ vx₀ U] at e1
  rw [← e1]
  obtain ⟨c₁, h1, -, h3⟩ := sumCol_delta (dim := A.dim) (word := macroWord m) (apex.2.map Prod.fst)
    (List.nodup_append.mp nd).1 c₀ vB (regionValue A m.1 (macroWord m) I R) (fun _ => [])
  rw [← regionValue_congr A m.1 (macroWord m) I R c₁ c₀ ?_, ← h3]
  · refine sumCol_congr A.dim (macroWord m) _ (List.nodup_append.mp nd).1 _ _ _ fun c' vc' _ => ?_
    have vc'' : ValidOn A.dim (macroWord m) c' apex.2 := fun p hp => vc' p.1 (List.mem_map_of_mem hp)
    congr 1
    by_cases hall : ∀ e ∈ apex.2.map Prod.fst, c' e = c₀ e
    · have : portsColour c' apex.2 = portsColour c₀ apex.2 :=
        portsColour_congr fun p hp => hall p.1 (List.mem_map_of_mem hp)
      have hx : x₀ = (portsColour c' apex.2).reverse := by rw [this]
      simp only [hx, ite_true]
      exact ite_eq_left_of_eq_true _ _ (eq_true hall)
    · have : ¬x₀ = (portsColour c' apex.2).reverse := by
        intro h
        apply hall
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact (portsColour_eq_of_valid vc'' v₀ (List.reverse_injective h).symm p hp)
      simp only [this, ite_false]
      exact ite_eq_right_of_eq_false _ _ (eq_false hall)
  · intro v hv p hp
    have hmem : p.1 ∈ m.ribbonNames := well.ports v (by rw [hm]; exact List.mem_append_left _ hv) p hp
    rcases List.mem_append.mp (hI.subset hmem) with hB | hI'
    · exact Or.inr (h1 _ hB)
    · exact Or.inl hI'

end Main

end SymPlGH.Decision.Even
