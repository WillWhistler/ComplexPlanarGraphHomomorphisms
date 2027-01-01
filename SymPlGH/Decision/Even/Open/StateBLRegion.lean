module

public import SymPlGH.Decision.Even.Open.StateBL

/-!
# The retirement of the closed tree of a black leaf petal

Lemma 14.9 and Theorem 42.1 (an unmarked tree is replaced by its expansion, and its row is allowed by
Lemma 14.22): the closed tree of `u` is retired into the content of the white face `W`. Its state is
read on assignments of its new legs (`closedStateOn`), so that the new content is the old content summed against the
closed tree for every index of the legs of the regions (`retireMap_closedOn_value`), and it is plane when closed trees
are (`retire_closed_mem`, from `ClosedPlane`).

* `retire_closed_mem`: the map of a region after a closed tree is retired into it is plane.
* `retireMap_closedOn_value`: its value at any index of the legs of the new reading is the sum over the summed legs of
  the old map, the closed tree and the indicators joining its new legs to those read by the region.
* `bl_region_inner`, `bl_region_outer`: the regions after the retirement into an inner face or the outer face, in the
  form of the field `region` of the frame steps of `LPStep`; `bl_region_outer_mul` when the trees of the outer content
  after the move read a factor more than before (a detached tree in place of an outer face).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Assignments -/

/-- Flipping the letters of a word keeps its assignments. -/
theorem valid_map_flip {dim : ℕ → ℕ} {w : Word} {l : List ℕ} (h : Valid dim (w.map flipLetter) l) :
    Valid dim w l :=
  List.forall₂_map_left_iff.mp h

/-- The indices of names in range read an assignment of their word. -/
theorem valid_map_of_lt (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ℓ : ℕ → ℕ) :
    ∀ ns : List ℕ, (∀ n ∈ ns, ℓ n < dim (ltr n).1) → Valid dim (ns.map ltr) (ns.map ℓ)
  | [], _ => List.Forall₂.nil
  | n :: ns, h => List.Forall₂.cons (h n List.mem_cons_self)
      (valid_map_of_lt dim ltr ℓ ns fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- The sum over the assignments of a word of zero is zero. -/
theorem sumOver_zero_bl (dim : ℕ → ℕ) (w : Word) : sumOver dim w (fun _ => (0 : ℂ)) = 0 := by
  have h := sumOver_mul_left dim w (0 : ℂ) (fun _ => (0 : ℂ))
  simp only [zero_mul] at h
  exact h

/-! ### The closed state -/

/-- **A closed tree read on the indices of its names at an assignment** is the closed tree at that assignment. -/
theorem closedState_map (K₀ : StrandKit) (T g : CTree) (N : List ℕ) (f : ℕ → ℕ) (hT : ∀ n ∈ T.legs, n ∈ N)
    (hg : ∀ n ∈ g.legs, n ∈ N) :
    closedState K₀ T g N (N.map f) =
      ∑ c : Fin K₀.q, T.val K₀ c.val (fun _ => 0) f * g.val K₀ c.val (fun _ => 0) f := by
  unfold closedState
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CTree.val_congr_legs T c.val (fun _ => 0) fun n hn => assign_map_mem f _ N (hT n hn),
    CTree.val_congr_legs g c.val (fun _ => 0) fun n hn => assign_map_mem f _ N (hg n hn)]

/-- The closed state on assignments of the new names is the closed state there. -/
theorem closedStateOn_of_valid {K₀ : StrandKit} {dim : ℕ → ℕ} {wd : Word} {nK : ℕ} {T g : CTree} {N v : List ℕ}
    (h : Valid dim wd (v.drop nK)) : closedStateOn K₀ dim wd nK T g N v = closedState K₀ T g N v := by
  unfold closedStateOn
  rw [ite_eq_left h]

/-- The closed state vanishes off the assignments of the new names. -/
theorem closedStateOn_of_not_valid {K₀ : StrandKit} {dim : ℕ → ℕ} {wd : Word} {nK : ℕ} {T g : CTree}
    {N v : List ℕ} (h : ¬ Valid dim wd (v.drop nK)) : closedStateOn K₀ dim wd nK T g N v = 0 := by
  unfold closedStateOn
  rw [ite_eq_right h]

/-! ### The map after the retirement is plane -/

/-- **The map of a region after a closed tree is retired into it is plane** (Theorem 42.1; its row
is allowed by Lemma 14.22),
when closed trees are (`ClosedPlane`): the old map plane on the reading `P K S`, the closed tree of the shore `s` with
legs `K d₂ d₁ᵣ`, and the new legs `c₁`, `c₂` read in place of `K` with the flipped letters of `d₁`, `d₂`. -/
theorem retire_closed_mem {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (hcl : ClosedPlane Kt letters decs PM) (s : Bool)
    (ltr : ℕ → Letter) {T g : CTree} {R : List ℕ → ℂ} (P K S c₁ c₂ d₁ d₂ : List ℕ)
    (hR : PM.mem ((P ++ K ++ S).map ltr) R)
    (hT : T.WF (Kt.strand s) letters ∧ T.word (Kt.strand s) = T.legs.map ltr ∧ T.DecsIn (decs s))
    (hg : g.WF (Kt.strand s) letters ∧ g.DecsIn (decs s) ∧ g.word (Kt.strand s) = g.legs.map ltr)
    (hTl : T.leaves = []) (hgl : g.leaves = []) (hlegs : T.legs ++ g.legs = K ++ d₂ ++ d₁.reverse)
    (hnd : (K ++ d₁ ++ d₂).Nodup) (h₁ : c₁.map ltr = (d₁.map ltr).map flipLetter)
    (h₂ : c₂.map ltr = (d₂.map ltr).map flipLetter) :
    PM.mem ((P ++ c₁ ++ c₂.reverse ++ S).map ltr)
      (retireMap Kt.dim (K.map ltr) R (closedStateOn (Kt.strand s) Kt.dim ((d₁ ++ d₂).map ltr) K.length T g
        (K ++ d₁ ++ d₂)) P.length c₁.length c₂.length) := by
  have perm : (K ++ d₁ ++ d₂).Perm (K ++ d₂ ++ d₁.reverse) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left K (List.perm_append_comm.trans
      (List.Perm.append_left d₂ (List.reverse_perm d₁).symm))
  have hnd' : (T.legs ++ g.legs).Nodup := by rw [hlegs]; exact perm.nodup_iff.mp hnd
  have hc := hcl s T g hT.1 hg.1 hT.2.2 hg.2.1 hTl hgl hnd'
  have hw : WordNode.dualWord (T.word (Kt.strand s) ++ g.word (Kt.strand s)) =
      (c₁.map ltr ++ c₂.reverse.map ltr) ++ WordNode.dualWord (K.map ltr) := by
    rw [hT.2.1, hg.2.2, ← List.map_append, hlegs]
    simp only [dualWord_eq_map_flip, List.map_append, List.map_reverse, List.reverse_append, List.reverse_reverse,
      h₁, h₂, List.append_assoc]
  have hrot := PM.rot (u := c₁.map ltr ++ c₂.reverse.map ltr) (v := WordNode.dualWord (K.map ltr)) (PM.cast hc hw)
  have lK : (WordNode.dualWord (K.map ltr)).length = K.length := by rw [dualWord_length, List.length_map]
  have lc₁ : c₁.length = d₁.length := by
    have := congrArg List.length h₁
    simpa using this
  have lc₂ : c₂.length = d₂.length := by
    have := congrArg List.length h₂
    simpa using this
  have hX : PM.mem (WordNode.dualWord (K.map ltr) ++ c₁.map ltr ++ c₂.reverse.map ltr) fun l =>
      closedStateOn (Kt.strand s) Kt.dim ((d₁ ++ d₂).map ltr) K.length T g (K ++ d₁ ++ d₂)
        ((l.take (K.map ltr).length).reverse ++ (l.drop (K.map ltr).length).take (c₁.map ltr).length ++
          (l.drop ((K.map ltr).length + (c₁.map ltr).length)).reverse) := by
    refine PM.ext (PM.cast hrot (by simp only [List.append_assoc])) fun l hl => ?_
    obtain ⟨k, u₁, u₂, rfl, hk, hu₁, hu₂⟩ := SymPlGH.Decision.Even.PlaneMaps.valid_split3 hl
    have v₁ : Valid Kt.dim (c₁.map ltr) u₁ := by
      have h1 := hl.take_append
      rw [List.length_append, List.take_left' (by rw [List.length_append, hk, hu₁])] at h1
      have h2 := h1.drop_append
      rwa [List.drop_left' hk] at h2
    have v₂ : Valid Kt.dim (c₂.reverse.map ltr) u₂ := by
      have h1 := hl.drop_append
      rwa [List.length_append, List.drop_left' (by rw [List.length_append, hk, hu₁])] at h1
    have lk : k.length = K.length := by rw [hk, lK]
    have lu₁ : u₁.length = d₁.length := by rw [hu₁, List.length_map, lc₁]
    have lu₂ : u₂.length = d₂.length := by rw [hu₂, List.length_map, List.length_reverse, lc₂]
    -- the argument of the retired state
    have hK : (K.map ltr).length = K.length := List.length_map _
    have a₁ : ((k ++ u₁ ++ u₂).take (K.map ltr).length).reverse = k.reverse := by
      rw [hK, List.append_assoc, List.take_left' lk]
    have a₂ : ((k ++ u₁ ++ u₂).drop (K.map ltr).length).take (c₁.map ltr).length = u₁ := by
      rw [hK, List.append_assoc, List.drop_left' lk, List.take_left' (by rw [← hu₁])]
    have a₃ : ((k ++ u₁ ++ u₂).drop ((K.map ltr).length + (c₁.map ltr).length)).reverse = u₂.reverse := by
      rw [hK, List.length_map, List.append_assoc, ← List.drop_drop, List.drop_left' lk,
        List.drop_left' (by rw [lc₁, lu₁])]
    rw [a₁, a₂, a₃]
    -- the rotated state
    have b : (k ++ u₁ ++ u₂).drop (WordNode.dualWord (K.map ltr)).length ++
        (k ++ u₁ ++ u₂).take (WordNode.dualWord (K.map ltr)).length = u₁ ++ u₂ ++ k := by
      rw [List.append_assoc, List.drop_left' hk, List.take_left' hk, List.append_assoc]
    show closedState (Kt.strand s) T g (T.legs ++ g.legs)
        ((k ++ u₁ ++ u₂).drop (WordNode.dualWord (K.map ltr)).length ++
          (k ++ u₁ ++ u₂).take (WordNode.dualWord (K.map ltr)).length).reverse = _
    rw [b]
    have vd : Valid Kt.dim ((d₁ ++ d₂).map ltr) ((k.reverse ++ u₁ ++ u₂.reverse).drop K.length) := by
      rw [List.append_assoc, List.drop_left' (by rw [List.length_reverse, lk]), List.map_append]
      refine List.rel_append (valid_map_flip (by rw [← h₁]; exact v₁)) (valid_map_flip ?_)
      rw [← h₂]
      refine List.forall₂_reverse_iff.mp ?_
      rw [List.reverse_reverse, ← List.map_reverse]
      exact v₂
    rw [closedStateOn_of_valid vd]
    -- both states read the same assignment
    obtain ⟨eK, e₁, e₂, -⟩ := map_assign_three (fun _ => 0) K d₁ d₂ k.reverse u₁ u₂.reverse hnd
      (by rw [List.length_reverse, lk]) lu₁ (by rw [List.length_reverse, lu₂])
    set f := assign (assign (assign (fun _ => 0) K k.reverse) d₁ u₁) d₂ u₂.reverse with hf
    have hN : (K ++ d₁ ++ d₂).map f = k.reverse ++ u₁ ++ u₂.reverse := by simp only [List.map_append, eK, e₁, e₂]
    have hN' : (T.legs ++ g.legs).map f = (u₁ ++ u₂ ++ k).reverse := by
      rw [hlegs]
      simp only [List.map_append, List.map_reverse, eK, e₁, e₂, List.reverse_append, List.append_assoc]
    have inN : ∀ n ∈ T.legs ++ g.legs, n ∈ K ++ d₁ ++ d₂ := fun n hn => by
      rw [hlegs] at hn
      exact perm.symm.mem_iff.mp hn
    rw [← hN, ← hN', closedState_map _ T g _ f (fun n hn => List.mem_append_left _ hn)
      (fun n hn => List.mem_append_right _ hn), closedState_map _ T g _ f
      (fun n hn => inN n (List.mem_append_left _ hn)) (fun n hn => inN n (List.mem_append_right _ hn))]
  have h := retireMap_mem PM (Pw := P.map ltr) (WK := K.map ltr) (Sw := S.map ltr) (C₁ := c₁.map ltr)
    (C₂ := c₂.reverse.map ltr) (PM.cast hR (by simp only [List.map_append])) hX
  simp only [List.length_map, List.length_reverse] at h
  exact PM.cast h (by simp only [List.map_append, List.map_reverse])

/-! ### The value of the map after the retirement -/

/-- The map after a retirement on the legs of the new reading. -/
theorem retireMap_apply (dim : ℕ → ℕ) (WK : Word) (R X : List ℕ → ℂ) (P S c₁ c₂ : List ℕ) (ℓ : ℕ → ℕ) :
    retireMap dim WK R X P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ) =
      sumOver dim WK fun k => R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ c₁.map ℓ ++ c₂.map ℓ) := by
  unfold retireMap
  simp only [List.map_append, List.append_assoc, List.map_reverse]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t (P.map ℓ) _ _ (by simp)).1, (t (P.map ℓ) _ _ (by simp)).2, (t (c₁.map ℓ) _ _ (by simp)).1,
    (t (c₁.map ℓ) _ _ (by simp)).2, (t ((c₂.map ℓ).reverse) _ _ (by simp)).1,
    (t ((c₂.map ℓ).reverse) _ _ (by simp)).2, List.reverse_reverse]

/-- **The value of the map after the retirement**, at every index of the legs: the sum over the summed legs of the old
map, the closed tree and the two indicators joining its new legs `d₁`, `d₂` to the new legs `c₁`, `c₂` of the region;
both vanish when `c₁` or `c₂` reads no assignment. -/
theorem retireMap_closedOn_value (dim : ℕ → ℕ) (ltr : ℕ → Letter) (K₀ : StrandKit) (T g : CTree)
    (R : List ℕ → ℂ) (P K S c₁ c₂ d₁ d₂ : List ℕ) (ℓ : ℕ → ℕ) (hnd : (K ++ d₁ ++ d₂).Nodup)
    (hout : ∀ n ∈ P ++ S ++ c₁ ++ c₂, n ∉ K ++ d₁ ++ d₂)
    (hd₁ : c₁.map (fun n => (ltr n).1) = d₁.map (fun n => (ltr n).1)) :
    retireMap dim (K.map ltr) R (closedStateOn K₀ dim ((d₁ ++ d₂).map ltr) K.length T g (K ++ d₁ ++ d₂))
        P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ) =
      sumVars (fun n => dim (ltr n).1) (K ++ d₁ ++ d₂) (fun ℓ'' =>
        R ((P ++ K ++ S).map ℓ'') * closedState K₀ T g (K ++ d₁ ++ d₂) ((K ++ d₁ ++ d₂).map ℓ'') *
          (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ'')) ℓ := by
  have lc₁ : (c₁.map ℓ).length = (d₁.map ltr).length := by
    have := congrArg List.length hd₁
    simpa using this
  have inKc₁ : ∀ n ∈ d₁, n ∈ K ++ d₁ ++ d₂ := fun n hn => List.mem_append_left _ (List.mem_append_right _ hn)
  have inKc₂ : ∀ n ∈ d₂, n ∈ K ++ d₁ ++ d₂ := fun n hn => List.mem_append_right _ hn
  by_cases hv : Valid dim (d₁.map ltr) (c₁.map ℓ) ∧ Valid dim (d₂.map ltr) (c₂.map ℓ)
  · rw [retireMap_value dim ltr R _ P K S c₁ c₂ d₁ d₂ ℓ hnd hout hv.1 hv.2]
    refine sumVars_congr_on _ _ _ _ ℓ fun ℓ'' hvis => ?_
    rw [closedStateOn_of_valid]
    have e : ((K ++ d₁ ++ d₂).map ℓ'').drop K.length = (d₁ ++ d₂).map ℓ'' := by
      rw [List.append_assoc, List.map_append, List.drop_left' (by simp)]
    rw [e]
    exact valid_map_of_lt dim ltr ℓ'' (d₁ ++ d₂) fun n hn =>
      hvis.1 n ((List.mem_append.mp hn).elim (inKc₁ n) (inKc₂ n))
  · rw [retireMap_apply, sumVars_congr_on _ _ _ (fun _ => 0) ℓ fun ℓ'' hvis => ?_, sumVars_zero]
    · rw [sumOver_congr dim (K.map ltr) (g := fun _ => 0) fun k hk => ?_, sumOver_zero_bl]
      rw [closedStateOn_of_not_valid, mul_zero]
      intro hv'
      have lk : k.length = K.length := by rw [← hk.length_eq, List.length_map]
      rw [List.append_assoc, List.drop_left' lk, List.map_append] at hv'
      have v₁ := hv'.take_append
      rw [List.take_left' lc₁] at v₁
      have v₂ := hv'.drop_append
      rw [List.drop_left' lc₁] at v₂
      exact hv ⟨v₁, v₂⟩
    · have e₁ : c₁.map ℓ'' = c₁.map ℓ := List.map_congr_left fun n hn =>
        hvis.2 n (hout n (List.mem_append_left _ (List.mem_append_right _ hn)))
      have e₂ : c₂.map ℓ'' = c₂.map ℓ := List.map_congr_left fun n hn => hvis.2 n (hout n (List.mem_append_right _ hn))
      have w₁ := valid_map_of_lt dim ltr ℓ'' d₁ fun n hn => hvis.1 n (inKc₁ n hn)
      have w₂ := valid_map_of_lt dim ltr ℓ'' d₂ fun n hn => hvis.1 n (inKc₂ n hn)
      show _ = (0 : ℂ)
      unfold joinVal
      by_cases j₁ : d₁.map ℓ'' = c₁.map ℓ''
      · by_cases j₂ : d₂.map ℓ'' = c₂.map ℓ''
        · exact absurd ⟨by rw [← e₁, ← j₁]; exact w₁, by rw [← e₂, ← j₂]; exact w₂⟩ hv
        · rw [ite_eq_right j₂, mul_zero, mul_zero]
      · rw [ite_eq_right j₁, zero_mul, mul_zero]

/-! ### The regions after the retirement -/

variable {D : Type} {Kt : OpenKit}

/-- **The regions after a retirement into an inner face** (the field `region` of the steps of `LPStep`), for every
index of the legs: the face listed first loses the block `K` of its reading and gains the new legs `c₁ c₂ᵣ`, its new map
retires the closed tree `T` with the graft `g`, and nothing else reads the summed legs. -/
theorem bl_region_inner {fr fr' : Frame D} (K₀ : StrandKit) (κ ℓ' : ℕ → ℕ) (Wds Wds' : List D) (R : List ℕ → ℂ)
    (rest : List (WRec D)) (P K S c₁ c₂ d₁ d₂ : List ℕ) (T g : CTree)
    (hwh : fr.whites = ⟨Wds, R⟩ :: rest)
    (hwh' : fr'.whites = ⟨Wds', retireMap Kt.dim (K.map fr'.ltr) R (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr)
      K.length T g (K ++ d₁ ++ d₂)) P.length c₁.length c₂.length⟩ :: rest)
    (hold : itemLegs (fr.dc.reading Wds) = P ++ K ++ S)
    (hnew : itemLegs (fr'.dc.reading Wds') = P ++ c₁ ++ c₂.reverse ++ S)
    (hrest : ∀ w ∈ rest, fr'.dc.reading w.ds = fr.dc.reading w.ds ∧
      ∀ n ∈ itemLegs (fr.dc.reading w.ds), n ∉ K ++ d₁ ++ d₂)
    (houter : fr'.outerVal Kt κ ℓ' = fr.outerVal Kt κ ℓ')
    (houter' : ∀ ℓ'', (∀ n, n ∉ K ++ d₁ ++ d₂ → ℓ'' n = ℓ' n) → fr.outerVal Kt κ ℓ'' = fr.outerVal Kt κ ℓ')
    (hnd : (K ++ d₁ ++ d₂).Nodup) (hout : ∀ n ∈ P ++ S ++ c₁ ++ c₂, n ∉ K ++ d₁ ++ d₂)
    (hd₁ : c₁.map (fun n => (fr'.ltr n).1) = d₁.map (fun n => (fr'.ltr n).1))
    (hT : T.leaves = []) (hg : g.leaves = []) (hTl : ∀ n ∈ T.legs, n ∈ K ++ d₁ ++ d₂)
    (hgl : ∀ n ∈ g.legs, n ∈ K ++ d₁ ++ d₂) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      sumVars (fr'.ldim Kt) (K ++ d₁ ++ d₂) (fun ℓ'' =>
        (∑ c : Fin K₀.q, T.val K₀ c.val κ ℓ'' * g.val K₀ c.val κ ℓ'') *
          (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ''))) ℓ' := by
  set Kc := K ++ d₁ ++ d₂
  set Rest : ℂ := (rest.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ')).prod * fr.outerVal Kt κ ℓ'
  have hrest' : ∀ ℓ'', (∀ n, n ∉ Kc → ℓ'' n = ℓ' n) →
      (rest.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ'')).prod * fr.outerVal Kt κ ℓ'' = Rest := by
    intro ℓ'' h
    rw [houter' ℓ'' h]
    congr 2
    refine List.map_congr_left fun w hw => ?_
    congr 1
    exact List.map_congr_left fun n hn => h n ((hrest w hw).2 n hn)
  have hR : (rest.map fun w => w.R ((itemLegs (fr'.dc.reading w.ds)).map ℓ')) =
      (rest.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ')) :=
    List.map_congr_left fun w hw => by rw [(hrest w hw).1]
  have lhs : fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      retireMap Kt.dim (K.map fr'.ltr) R (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr) K.length T g Kc)
        P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ') * Rest := by
    simp only [Frame.regionProd, hwh', List.map_cons, List.prod_cons, hnew, hR, Rest, houter]
    ring
  rw [lhs, retireMap_closedOn_value Kt.dim fr'.ltr K₀ T g R P K S c₁ c₂ d₁ d₂ ℓ' hnd hout hd₁,
    ← sumVars_mul_right]
  refine sumVars_congr_on _ _ _ _ ℓ' fun ℓ'' hv => ?_
  have h := hrest' ℓ'' hv.2
  rw [← closedState_eq K₀ T g Kc hnd hT hg hTl hgl κ ℓ'']
  simp only [Frame.regionProd, hwh, List.map_cons, List.prod_cons, hold]
  rw [← h]
  ring

/-- **The regions after a retirement into the outer face, the trees of the outer content multiplied by a factor**,
for every index of the legs: the inner faces keep their maps and readings, the outer reading loses the block `K` and
gains the new legs `c₁ c₂ᵣ`, the outer map retires the closed tree, the trees of the outer content after the move read
`F` times those before, and the trees of the outer content before do not read the summed legs. -/
theorem bl_region_outer_mul {fr fr' : Frame D} (K₀ : StrandKit) (κ ℓ' : ℕ → ℕ) (P K S c₁ c₂ d₁ d₂ : List ℕ)
    (T g : CTree) (F : ℂ) (hwh : fr'.whites = fr.whites)
    (hwr : ∀ w ∈ fr.whites, fr'.dc.reading w.ds = fr.dc.reading w.ds ∧
      ∀ n ∈ itemLegs (fr.dc.reading w.ds), n ∉ K ++ d₁ ++ d₂)
    (hmap : fr'.outerMap ((itemLegs fr'.outerReading).map ℓ') = retireMap Kt.dim (K.map fr'.ltr) fr.outerMap
      (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr) K.length T g (K ++ d₁ ++ d₂)) P.length c₁.length c₂.length
        ((itemLegs fr'.outerReading).map ℓ'))
    (hold : itemLegs fr.outerReading = P ++ K ++ S)
    (hnew : itemLegs fr'.outerReading = P ++ c₁ ++ c₂.reverse ++ S)
    (hpieces : (fr'.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod =
      F * (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod)
    (hpieces' : ∀ ℓ'', (∀ n, n ∉ K ++ d₁ ++ d₂ → ℓ'' n = ℓ' n) →
      (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ'').prod = (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod)
    (hnd : (K ++ d₁ ++ d₂).Nodup) (hout : ∀ n ∈ P ++ S ++ c₁ ++ c₂, n ∉ K ++ d₁ ++ d₂)
    (hd₁ : c₁.map (fun n => (fr'.ltr n).1) = d₁.map (fun n => (fr'.ltr n).1))
    (hT : T.leaves = []) (hg : g.leaves = []) (hTl : ∀ n ∈ T.legs, n ∈ K ++ d₁ ++ d₂)
    (hgl : ∀ n ∈ g.legs, n ∈ K ++ d₁ ++ d₂) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      F * sumVars (fr'.ldim Kt) (K ++ d₁ ++ d₂) (fun ℓ'' =>
        (∑ c : Fin K₀.q, T.val K₀ c.val κ ℓ'' * g.val K₀ c.val κ ℓ'') *
          (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ''))) ℓ' := by
  set Kc := K ++ d₁ ++ d₂
  set Rest : ℂ := fr.regionProd ℓ' * (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod
  have hrest' : ∀ ℓ'', (∀ n, n ∉ Kc → ℓ'' n = ℓ' n) →
      fr.regionProd ℓ'' * (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ'').prod = Rest := by
    intro ℓ'' h
    rw [hpieces' ℓ'' h]
    simp only [Rest, Frame.regionProd]
    congr 2
    refine List.map_congr_left fun w hw => ?_
    congr 1
    exact List.map_congr_left fun n hn => h n ((hwr w hw).2 n hn)
  have lhs : fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      F * (retireMap Kt.dim (K.map fr'.ltr) fr.outerMap
        (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr) K.length T g Kc)
          P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ') * Rest) := by
    have hW : (fr.whites.map fun w => w.R ((itemLegs (fr'.dc.reading w.ds)).map ℓ')) =
        (fr.whites.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ')) :=
      List.map_congr_left fun w hw => by rw [(hwr w hw).1]
    have e₁ : fr'.regionProd ℓ' = fr.regionProd ℓ' := by
      simp only [Frame.regionProd]
      rw [hwh, hW]
    have e₂ : fr'.outerVal Kt κ ℓ' = F * (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod *
        retireMap Kt.dim (K.map fr'.ltr) fr.outerMap (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr) K.length T g
          Kc) P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ') := by
      unfold Frame.outerVal
      rw [hpieces, hmap, hnew]
    rw [e₁, e₂]
    simp only [Rest]
    ring
  rw [lhs, retireMap_closedOn_value Kt.dim fr'.ltr K₀ T g fr.outerMap P K S c₁ c₂ d₁ d₂ ℓ' hnd hout hd₁,
    ← sumVars_mul_right]
  congr 1
  refine sumVars_congr_on _ _ _ _ ℓ' fun ℓ'' hv => ?_
  have h := hrest' ℓ'' hv.2
  rw [← closedState_eq K₀ T g Kc hnd hT hg hTl hgl κ ℓ'']
  simp only [Frame.outerVal, hold]
  rw [← h]
  ring

/-- **The regions after a retirement into the outer face**, for every index of the legs: the inner faces keep their
maps and readings, the outer reading loses the block `K` and gains the new legs `c₁ c₂ᵣ`, the outer map retires the
closed tree, and the trees of the outer content do not read the summed legs. -/
theorem bl_region_outer {fr fr' : Frame D} (K₀ : StrandKit) (κ ℓ' : ℕ → ℕ) (P K S c₁ c₂ d₁ d₂ : List ℕ)
    (T g : CTree) (hwh : fr'.whites = fr.whites)
    (hwr : ∀ w ∈ fr.whites, fr'.dc.reading w.ds = fr.dc.reading w.ds ∧
      ∀ n ∈ itemLegs (fr.dc.reading w.ds), n ∉ K ++ d₁ ++ d₂)
    (hmap : fr'.outerMap ((itemLegs fr'.outerReading).map ℓ') = retireMap Kt.dim (K.map fr'.ltr) fr.outerMap
      (closedStateOn K₀ Kt.dim ((d₁ ++ d₂).map fr'.ltr) K.length T g (K ++ d₁ ++ d₂)) P.length c₁.length c₂.length
        ((itemLegs fr'.outerReading).map ℓ'))
    (hold : itemLegs fr.outerReading = P ++ K ++ S)
    (hnew : itemLegs fr'.outerReading = P ++ c₁ ++ c₂.reverse ++ S)
    (hpieces : (fr'.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod = (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod)
    (hpieces' : ∀ ℓ'', (∀ n, n ∉ K ++ d₁ ++ d₂ → ℓ'' n = ℓ' n) →
      (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ'').prod = (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod)
    (hnd : (K ++ d₁ ++ d₂).Nodup) (hout : ∀ n ∈ P ++ S ++ c₁ ++ c₂, n ∉ K ++ d₁ ++ d₂)
    (hd₁ : c₁.map (fun n => (fr'.ltr n).1) = d₁.map (fun n => (fr'.ltr n).1))
    (hT : T.leaves = []) (hg : g.leaves = []) (hTl : ∀ n ∈ T.legs, n ∈ K ++ d₁ ++ d₂)
    (hgl : ∀ n ∈ g.legs, n ∈ K ++ d₁ ++ d₂) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      sumVars (fr'.ldim Kt) (K ++ d₁ ++ d₂) (fun ℓ'' =>
        (∑ c : Fin K₀.q, T.val K₀ c.val κ ℓ'' * g.val K₀ c.val κ ℓ'') *
          (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ''))) ℓ' := by
  have h := bl_region_outer_mul K₀ κ ℓ' P K S c₁ c₂ d₁ d₂ T g 1 hwh hwr hmap hold hnew (by rw [hpieces, one_mul])
    hpieces' hnd hout hd₁ hT hg hTl hgl
  rwa [one_mul] at h

end SymPlGH.Decision.Even.Open
