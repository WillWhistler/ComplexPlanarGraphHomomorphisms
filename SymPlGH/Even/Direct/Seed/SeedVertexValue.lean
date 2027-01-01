module

public import SymPlGH.Even.Direct.Seed.SeedVertex

/-!
# The value of the vertex gadget

See Section 14. Summed over its internal ribbons, the vertex gadget of `gadgetNodes` is the
vertex tensor `X_v` of Lemma 14.13, the decoder of Lemma 14.21 read on the host path after the corner of
`i_0`:

`∑_x c · f(x) · γ(x)^m · P_x(in, out) · ∏_(k ≥ 1) [leg of i_k = x] · ∏ v_(C(x))^(-1)(drops)`

(`gadget_value`). The COPY node forces the roots to the colour of the leg of `i_0`
(`sumCol_copyForce`); the host product of the corner of `i_0` with the fringe corner is
`[a = x] P_x` (`corner_overlap_same`); the decoder and the vertex state give the moment
(`EntranceCoupons.vertexValue`); the tail gives the legs and the dropped letters (`tail_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (ws : WordProgram) (word : ℕ → Word) (nm : ℕ → ℕ → ℕ)

/-- The sum over a one-letter ribbon of a strand of the shore `s`. -/
theorem sumCol_strand (s : Bool) (e : ℕ) (we : word e = [(T.L.strand s,false)]) (f : (ℕ → List ℕ) → K')
    (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word [e] f c = ∑ i : Fin T.q, f (Function.update c e [i.val]) := by
  rw [sumCol_single T.alphabet.dim word e _ we]
  exact ReplayTable.sum_dim_eq T (T.dim_strand s) (fun i => f (Function.update c e [i]))

/-- The sum over a one-letter host ribbon. -/
theorem sumCol_host (e : ℕ) (we : word e = [(T.L.host,false)]) (f : (ℕ → List ℕ) → K')
    (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word [e] f c = ∑ i : Fin T.q, f (Function.update c e [i.val]) := by
  rw [sumCol_single T.alphabet.dim word e _ we]
  exact ReplayTable.sum_dim_eq T T.dim_host (fun i => f (Function.update c e [i]))

/-- **The vertex gadget below the leg of `i_0`** (Section 14): with the leg of
`i_0` and every root at the colour `x`, the sum over the host ribbon after the corner of `i_0`, the
decoder leg, the tail and the decoder input of the corner, the fringe corner, the decoder, the vertex
state and the tail is `c · f(x) · γ(x)^m · P_x(a, b) · ∏ [legs = x] · ∏ v(drops)`. -/
theorem rest_value (qne : (T.q : K') ≠ 0) (inj : NamesInj nm) (s : Bool) (n i0 : ℕ) (ds : List ℕ) (hin : ℕ)
    (hn : n < E.fieldCount s) (hgrade : E.grade s n = gradeOf E.N (ds.length + 1)) (nd : (i0 :: ds).Nodup)
        (hinOut : hin ∉ gadgetInternal nm i0 ds)
    (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (wHost : word (nm 8 i0) = [(T.L.host,false)]) (wDecLeg : word (nm 5 i0) = [(T.L.strand s,false)])
    (wDecIn : word (nm 6 i0) = E.zword s n)
    (words : TailWords T E s nm word (gradeOf E.N (ds.length + 1)) i0 ds)
    (x a b : ℕ) (hx : x < T.q) (c : ℕ → List ℕ) (cx : c (nm 4 i0) = [x]) (roots : ∀ e ∈ ds, c (nm 3 e) = [x])
    (ha : c hin = [a]) (hb : c (nm 7 i0) = [b])
    (legs : ∀ e ∈ ds, Valid T.alphabet.dim [(T.L.strand s,false)] (c (nm 4 e)))
    (drops : ∀ r ∈ tailDrops nm i0 ds, Valid T.alphabet.dim (E.str s 1) (c r)) :
    sumCol T.alphabet.dim word (nm 8 i0 :: nm 5 i0 :: (tailInternal nm i0 ds ++ [nm 6 i0]))
        (fun c' => vertexTensor T.alphabet ws word c' (cornerNode (T.L.corner s) (nm 4 i0) hin (nm 8 i0)) *
          (vertexTensor T.alphabet ws word c' (cornerNode (T.L.corner s) (nm 5 i0) (nm 8 i0) (nm 7 i0)) *
            (vertexTensor T.alphabet ws word c' (decoderNode (E.dec s n) (nm 6 i0) (nm 5 i0)) *
              (vertexTensor T.alphabet ws word c' (vstateNode (E.vnode s n) (nm 0 i0) (nm 6 i0)) *
                nodeProd T ws word (tailNodes T E s nm (gradeOf E.N (ds.length + 1)) i0 ds) c')))) c =
      ι (E.vconst s n) * ι (field s n x) * E.gauge s x ^ (gradeOf E.N (ds.length + 1)) *
        cornerIn T s x a * cornerOut T s x b *
        ((ds.map fun e => if c (nm 4 e) = [x] then (1 : K') else 0).prod *
          ((tailDrops nm i0 ds).map fun r => E.vec s 1 x (c r)).prod) := by
  set j0 := gradeOf E.N (ds.length + 1) with hj0
  have j0pos : 1 ≤ j0 := gradeOf_pos _ _
  have j0le : j0 ≤ E.N := gradeOf_le _ _ E.N_pos
  have i0Out : i0 ∉ ds := (List.nodup_cons.mp nd).1
  have ne : ∀ t t' d d', t < 9 → t' < 9 → (t ≠ t' ∨ d ≠ d') → nm t d ≠ nm t' d' := by
    intro t t' d d' ht ht' h eq
    have := inj t d t' d' ht ht' eq
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  have tailPort : ∀ r ∈ nodePorts (tailNodes T E s nm j0 i0 ds), r = nm 0 i0 ∨ r = nm 1 i0 ∨
      ∃ t < 5, ∃ e ∈ ds, r = nm t e := fun r hr => mem_tailPorts T E s nm j0 i0 ds r hr
  -- a tag of `i_0` other than `0` and `1` is not a port of the tail
  have tailAvoid : ∀ t, t < 9 → t ≠ 0 → t ≠ 1 → nm t i0 ∉ nodePorts (tailNodes T E s nm j0 i0 ds) := by
    intro t ht h0 h1 hr
    rcases tailPort _ hr with h | h | ⟨t',ht',e,he,h⟩
    · exact h0 (inj t i0 0 i0 ht (by omega) h).1
    · exact h1 (inj t i0 1 i0 ht (by omega) h).1
    · exact i0Out ((inj t i0 t' e ht (by omega) h).2 ▸ he)
  have indepNode : ∀ (v : MacroVertex) (S : List ℕ), (∀ e ∈ S, e ∉ v.2.map Prod.fst) →
      Indep (fun c' => vertexTensor T.alphabet ws word c' v) S :=
    fun v S away c' e l he => vertexTensor_update T.alphabet ws word c' v e l (away e he)
  have internalNd := tailInternal_nodup nm inj i0 ds nd
  have tailIntMem : ∀ r ∈ tailInternal nm i0 ds, (r = nm 0 i0 ∧ ds ≠ []) ∨ ∃ e ∈ ds, (r = nm 2 e ∨
      (r = nm 0 e ∧ e ∈ ds.dropLast)) :=
    fun r hr => mem_tailInternal nm i0 ds r hr
  -- the tags of `i_0` other than `0` are not summed in the tail
  have notTailInt : ∀ t, t < 9 → t ≠ 0 → nm t i0 ∉ tailInternal nm i0 ds := by
    intro t ht h0 hr
    rcases tailIntMem _ hr with ⟨h,_⟩ | ⟨e,he,h | ⟨h,_⟩⟩
    · exact h0 (inj t i0 0 i0 ht (by omega) h).1
    · exact i0Out ((inj t i0 2 e ht (by omega) h).2 ▸ he)
    · exact i0Out ((inj t i0 0 e ht (by omega) h).2 ▸ he)
  have listNd : (nm 8 i0 :: nm 5 i0 :: (tailInternal nm i0 ds ++ [nm 6 i0])).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,?_⟩⟩
    · simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or]
      exact ⟨ne 8 5 i0 i0 (by omega) (by omega) (Or.inl (by omega)),notTailInt 8 (by omega) (by omega),
        ne 8 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩
    · simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨notTailInt 5 (by omega) (by omega),ne 5 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩
    · exact List.nodup_append.mpr ⟨internalNd,List.nodup_singleton _,fun r hr r' hr' => by
        rw [List.mem_singleton.mp hr']
        rintro rfl
        exact notTailInt 6 (by omega) (by omega) hr⟩
  set A := cornerNode (T.L.corner s) (nm 4 i0) hin (nm 8 i0)
  set B := cornerNode (T.L.corner s) (nm 5 i0) (nm 8 i0) (nm 7 i0)
  set C := decoderNode (E.dec s n) (nm 6 i0) (nm 5 i0)
  set D := vstateNode (E.vnode s n) (nm 0 i0) (nm 6 i0)
  set Tl := tailNodes T E s nm j0 i0 ds
  have hinIn : ∀ r, r ∈ gadgetInternal nm i0 ds → hin ≠ r := fun r hr h => hinOut (h ▸ hr)
  -- step 1: the host ribbon between the corner of `i_0` and the fringe corner
  rw [show (fun c' => vertexTensor T.alphabet ws word c' A * (vertexTensor T.alphabet ws word c' B *
      (vertexTensor T.alphabet ws word c' C * (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c')))) =
      fun c' => (vertexTensor T.alphabet ws word c' A * vertexTensor T.alphabet ws word c' B) *
        (vertexTensor T.alphabet ws word c' C * (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c')) from
    funext fun _ => by ring]
  rw [sumCol_cons_contract T.alphabet.dim word (nm 8 i0) _ listNd _ _ (by
    refine Indep.mul (indepNode C _ ?_) (Indep.mul (indepNode D _ ?_) (indep_nodes T.alphabet ws word Tl _ ?_))
    · intro e he
      rw [List.mem_singleton.mp he]
      simp only [C,decoderNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne 8 6 i0 i0 (by omega) (by omega) (Or.inl (by omega)),
          ne 8 5 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩
    · intro e he
      rw [List.mem_singleton.mp he]
      simp only [D,vstateNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne 8 0 i0 i0 (by omega) (by omega) (Or.inl (by omega)),
          ne 8 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩
    · intro e he
      rw [List.mem_singleton.mp he]
      exact tailAvoid 8 (by omega) (by omega) (by omega)) c]
  have J1nd := (List.nodup_cons.mp listNd).2
  rw [sumCol_congr T.alphabet.dim word _ J1nd _
    (fun c' => (cornerIn T s x a * (if c' (nm 5 i0) = [x] then (1 : K') else 0) * cornerOut T s x b) *
      (vertexTensor T.alphabet ws word c' C * (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c'))) c
    (fun c' valid outside => by
      congr 1
      obtain ⟨a',ha',a'q⟩ := valid_single T.alphabet.dim (wDecLeg ▸ valid _ List.mem_cons_self)
      rw [T.dim_strand] at a'q
      have c4 : c' (nm 4 i0) = [x] := by
        rw [outside _ (by
          simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or]
          exact ⟨ne 4 5 i0 i0 (by omega) (by omega) (Or.inl (by omega)),notTailInt 4 (by omega) (by omega),
            ne 4 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩)]
        exact cx
      have cin : c' hin = [a] := by
        rw [outside _ (by
          intro h
          refine hinOut ?_
          simp only [gadgetInternal,List.mem_cons,List.mem_append,List.mem_map]
          simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
          tauto)]
        exact ha
      have c7 : c' (nm 7 i0) = [b] := by
        rw [outside _ (by
          simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or]
          exact ⟨ne 7 5 i0 i0 (by omega) (by omega) (Or.inl (by omega)),notTailInt 7 (by omega) (by omega),
            ne 7 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩)]
        exact hb
      rw [sumCol_host T word (nm 8 i0) wHost]
      have n84 : nm 4 i0 ≠ nm 8 i0 := ne 4 8 i0 i0 (by omega) (by omega) (Or.inl (by omega))
      have n85 : nm 5 i0 ≠ nm 8 i0 := ne 5 8 i0 i0 (by omega) (by omega) (Or.inl (by omega))
      have n87 : nm 7 i0 ≠ nm 8 i0 := ne 7 8 i0 i0 (by omega) (by omega) (Or.inl (by omega))
      have hin8 : hin ≠ nm 8 i0 := hinIn _ (by simp [gadgetInternal])
      have each : ∀ h : Fin T.q, vertexTensor T.alphabet ws word (Function.update c' (nm 8 i0) [h.val]) A *
          vertexTensor T.alphabet ws word (Function.update c' (nm 8 i0) [h.val]) B =
          cornerIn T s x a * cornerOut T s a' b * (cornerOut T s x h.val * cornerIn T s a' h.val) := by
        intro h
        rw [vertexTensor_corner T ws word s _ _ _ _ x a h.val (by rw [Function.update_of_ne n84,c4])
            (by rw [Function.update_of_ne hin8,cin]) (Function.update_self _ _ _),
          vertexTensor_corner T ws word s _ _ _ _ a' h.val b (by rw [Function.update_of_ne n85,ha'])
            (Function.update_self _ _ _) (by rw [Function.update_of_ne n87,c7])]
        ring
      rw [Finset.sum_congr rfl fun h _ => each h,← Finset.mul_sum,corner_overlap_same T qne s x a' hx a'q,ha']
      by_cases h : a' = x
      · subst h; simp
      · have : ([a'] : List ℕ) ≠ [x] := fun e => h (List.singleton_inj.mp e)
        simp [h,this])]
  -- step 2: the decoder leg takes the colour `x`
  rw [show (fun c' => (cornerIn T s x a * (if c' (nm 5 i0) = [x] then (1 : K') else 0) * cornerOut T s x b) *
      (vertexTensor T.alphabet ws word c' C * (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c'))) =
      fun c' => ((cornerIn T s x a * (if c' (nm 5 i0) = [x] then (1 : K') else 0) * cornerOut T s x b) *
        vertexTensor T.alphabet ws word c' C) * (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c') from
    funext fun _ => by ring]
  rw [sumCol_cons_contract T.alphabet.dim word (nm 5 i0) _ J1nd _ _ (by
    refine Indep.mul (indepNode D _ ?_) (indep_nodes T.alphabet ws word Tl _ ?_)
    · intro e he
      rw [List.mem_singleton.mp he]
      simp only [D,vstateNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne 5 0 i0 i0 (by omega) (by omega) (Or.inl (by omega)),
          ne 5 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))⟩
    · intro e he
      rw [List.mem_singleton.mp he]
      exact tailAvoid 5 (by omega) (by omega) (by omega)) c]
  have J2nd := (List.nodup_cons.mp J1nd).2
  rw [sumCol_congr T.alphabet.dim word _ J2nd _
    (fun c' => (cornerIn T s x a * cornerOut T s x b *
      T.alphabet.coupon (E.dec s n) [] (E.zword s n ++ [(T.L.strand s,false)]) (c' (nm 6 i0) ++ [x]) []) *
      (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c')) c
    (fun c' _ _ => by
      congr 1
      rw [sumCol_strand T word s (nm 5 i0) wDecLeg]
      have n65 : nm 6 i0 ≠ nm 5 i0 := ne 6 5 i0 i0 (by omega) (by omega) (Or.inl (by omega))
      simp only [C,vertexTensor_decoderNode,Function.update_self,Function.update_of_ne n65,wDecIn,wDecLeg]
      rw [Finset.sum_eq_single ⟨x,hx⟩]
      · simp
      · intro h _ hne
        have : ([h.val] : List ℕ) ≠ [x] := fun e => hne (Fin.ext (List.singleton_inj.mp e))
        simp [this]
      · simp)]
  -- step 3: the decoder input, by the vertex state of the entrance
  rw [show (fun c' => (cornerIn T s x a * cornerOut T s x b *
      T.alphabet.coupon (E.dec s n) [] (E.zword s n ++ [(T.L.strand s,false)]) (c' (nm 6 i0) ++ [x]) []) *
      (vertexTensor T.alphabet ws word c' D * nodeProd T ws word Tl c')) =
      fun c' => (cornerIn T s x a * cornerOut T s x b) * (nodeProd T ws word Tl c' *
        (T.alphabet.coupon (E.dec s n) [] (E.zword s n ++ [(T.L.strand s,false)]) (c' (nm 6 i0) ++ [x]) [] *
          vertexTensor T.alphabet ws word c' D)) from funext fun _ => by ring]
  rw [sumCol_const_mul,sumCol_append]
  have pieceWord : word (nm 0 i0) = E.str s j0 := tailWords_piece T E word s nm words
  rw [sumCol_congr T.alphabet.dim word _ internalNd _
    (fun c' => (ι (E.vconst s n) * ι (field s n x) * E.gauge s x ^ j0) *
      (E.vec s j0 x (c' (nm 0 i0)) * nodeProd T ws word Tl c')) c
    (fun c' valid outside => by
      rw [sumCol_mul_left T.alphabet.dim word [nm 6 i0] (nodeProd T ws word Tl) _
        (indep_nodes T.alphabet ws word Tl _ fun e he => by
          rw [List.mem_singleton.mp he]
          exact tailAvoid 6 (by omega) (by omega) (by omega))]
      have pieceValid : Valid T.alphabet.dim (E.str s j0) (c' (nm 0 i0)) := by
        by_cases hd : ds = []
        · subst hd
          have same : c' (nm 0 i0) = c (nm 0 i0) := outside _ (by simp [tailInternal])
          rw [same,hj0]
          simp only [List.length_nil,zero_add,gradeOf_one]
          exact drops _ (by simp [tailDrops])
        · obtain ⟨e,es,rfl⟩ := List.exists_cons_of_ne_nil hd
          have := valid (nm 0 i0) (by simp [tailInternal])
          rwa [pieceWord] at this
      have n06 : nm 0 i0 ≠ nm 6 i0 := ne 0 6 i0 i0 (by omega) (by omega) (Or.inl (by omega))
      simp only [sumCol,D,vertexTensor_vstate,Function.update_self,Function.update_of_ne n06,wDecIn,hws,
        Expr.eval_append T.alphabet E.fixedWords more _ (E.vnodeWithin s n)]
      rw [sumOver_congr T.alphabet.dim _ fun _ _ => mul_comm _ _, E.vertexValue s n hn x hx _ (hgrade ▸ pieceValid),
          hgrade]
      ring)]
  rw [sumCol_const_mul,tail_value T E ws word s nm inj more hws x hx ds j0 i0 c nd rfl words roots legs drops]
  ring

/-- The roots of the later darts of a tail carry the strand word. -/
theorem tailWords_root (s : Bool) : ∀ {g d : ℕ} {ds : List ℕ} (_ : TailWords T E s nm word g d ds), ∀ e ∈ ds,
    word (nm 3 e) = [(T.L.strand s,false)]
  | _, _, [], _ => by simp
  | _, _, e :: rest, h => by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact h.2.2.2.1
      · exact tailWords_root s h.2.2.2.2.2 e' he'

/-- The sum over the first ribbon, a strand of the shore `s`. -/
theorem sumCol_cons_strand (s : Bool) (e : ℕ) (es : List ℕ) (we : word e = [(T.L.strand s,false)])
    (f : (ℕ → List ℕ) → K') (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (e :: es) f c = ∑ i : Fin T.q, sumCol T.alphabet.dim word es f
        (Function.update c e [i.val]) := by
  rw [sumCol_cons_single T.alphabet.dim word e _ we]
  exact ReplayTable.sum_dim_eq T (T.dim_strand s) (fun i => sumCol T.alphabet.dim word es f (Function.update c e [i]))

/-- **The value of the vertex gadget** (Section 14): summed over its
internal ribbons, the gadget of the state `n` at the vertex with black darts `i_0 :: ds` is
`∑_x c · f(x) · γ(x)^m · P_x(a, b) · ∏_(e ∈ ds) [leg of e = x] · ∏ v_(C(x))^(-1)(drops)`, where `a`
and `b` are the colours of the host ribbon entering the corner of `i_0` and of the host ribbon
leaving the fringe leaf. -/
theorem gadget_value (qne : (T.q : K') ≠ 0) (inj : NamesInj nm) (s : Bool) (n i0 : ℕ) (ds : List ℕ) (hin : ℕ)
    (hn : n < E.fieldCount s) (hgrade : E.grade s n = gradeOf E.N (ds.length + 1)) (nd : (i0 :: ds).Nodup)
        (hinOut : hin ∉ gadgetInternal nm i0 ds)
    (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (wLeg0 : word (nm 4 i0) = [(T.L.strand s,false)])
    (wHost : word (nm 8 i0) = [(T.L.host,false)]) (wDecLeg : word (nm 5 i0) = [(T.L.strand s,false)])
    (wDecIn : word (nm 6 i0) = E.zword s n)
    (words : TailWords T E s nm word (gradeOf E.N (ds.length + 1)) i0 ds)
    (a b : ℕ) (c : ℕ → List ℕ) (ha : c hin = [a]) (hb : c (nm 7 i0) = [b])
    (legs : ∀ e ∈ ds, Valid T.alphabet.dim [(T.L.strand s,false)] (c (nm 4 e)))
    (drops : ∀ r ∈ tailDrops nm i0 ds, Valid T.alphabet.dim (E.str s 1) (c r)) :
    sumCol T.alphabet.dim word (gadgetInternal nm i0 ds) (nodeProd T ws word (gadgetNodes T E nm s n i0 ds hin)) c =
      ∑ x : Fin T.q, ι (E.vconst s n) * ι (field s n x) *
        E.gauge s x ^ (gradeOf E.N (ds.length + 1)) * cornerIn T s x a * cornerOut T s x b *
        ((ds.map fun e => if c (nm 4 e) = [x.val] then (1 : K') else 0).prod *
          ((tailDrops nm i0 ds).map fun r => E.vec s 1 x (c r)).prod) := by
  have i0Out : i0 ∉ ds := (List.nodup_cons.mp nd).1
  have dsNd : ds.Nodup := (List.nodup_cons.mp nd).2
  have ne : ∀ t t' d d', t < 9 → t' < 9 → (t ≠ t' ∨ d ≠ d') → nm t d ≠ nm t' d' := by
    intro t t' d d' ht ht' h eq
    have := inj t d t' d' ht ht' eq
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  have memRoots : ∀ r, r ∈ ds.map (nm 3) → ∃ e ∈ ds, r = nm 3 e := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact ⟨e,he,rfl⟩
  have rootsNd : (ds.map (nm 3)).Nodup :=
    dsNd.map_on fun e _ e' _ h => (inj 3 e 3 e' (by omega) (by omega) h).2
  unfold gadgetInternal
  rw [sumCol_cons_strand T word s (nm 4 i0) _ wLeg0]
  refine Finset.sum_congr rfl fun x _ => ?_
  set c1 := Function.update c (nm 4 i0) [x.val] with hc1
  rw [sumCol_append]
  set G : (ℕ → List ℕ) → K' := fun c' => sumCol T.alphabet.dim word
    (nm 8 i0 :: nm 5 i0 :: (tailInternal nm i0 ds ++ [nm 6 i0]))
    (fun c'' => vertexTensor T.alphabet ws word c'' (cornerNode (T.L.corner s) (nm 4 i0) hin (nm 8 i0)) *
      (vertexTensor T.alphabet ws word c'' (cornerNode (T.L.corner s) (nm 5 i0) (nm 8 i0) (nm 7 i0)) *
        (vertexTensor T.alphabet ws word c'' (decoderNode (E.dec s n) (nm 6 i0) (nm 5 i0)) *
          (vertexTensor T.alphabet ws word c'' (vstateNode (E.vnode s n) (nm 0 i0) (nm 6 i0)) *
            nodeProd T ws word (tailNodes T E s nm (gradeOf E.N (ds.length + 1)) i0 ds) c'')))) c' with hG
  have rest3Out : ∀ r ∈ nm 4 i0 :: ds.map (nm 3),
      r ∉ nm 8 i0 :: nm 5 i0 :: (tailInternal nm i0 ds ++ [nm 6 i0]) := by
    intro r hr hr'
    have tagOf : ∃ t, (t = 4 ∨ t = 3) ∧ ∃ d ∈ i0 :: ds, r = nm t d := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨4,Or.inl rfl,i0,List.mem_cons_self,rfl⟩
      · obtain ⟨e,he,rfl⟩ := memRoots r hr
        exact ⟨3,Or.inr rfl,e,List.mem_cons_of_mem i0 he,rfl⟩
    obtain ⟨t,ht,d,hd,rfl⟩ := tagOf
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hr'
    rcases hr' with h | h | h | h
    · exact absurd (inj t d 8 i0 (by omega) (by omega) h).1 (by omega)
    · exact absurd (inj t d 5 i0 (by omega) (by omega) h).1 (by omega)
    · rcases mem_tailInternal nm i0 ds _ h with ⟨h,_⟩ | ⟨e,_,h | ⟨h,_⟩⟩
      · exact absurd (inj t d 0 i0 (by omega) (by omega) h).1 (by omega)
      · exact absurd (inj t d 2 e (by omega) (by omega) h).1 (by omega)
      · exact absurd (inj t d 0 e (by omega) (by omega) h).1 (by omega)
    · exact absurd (inj t d 6 i0 (by omega) (by omega) h).1 (by omega)
  rw [sumCol_congr T.alphabet.dim word _ rootsNd _
    (fun c' => (if AllEqual (x.val :: (ds.map (nm 3)).flatMap c') then (1 : K') else 0) * G c') c1
    (fun c' _ outside => by
      have c4 : c' (nm 4 i0) = [x.val] := by
        rw [outside _ fun h => by
          obtain ⟨e,he,h⟩ := memRoots _ h
          exact i0Out ((inj 4 i0 3 e (by omega) (by omega) h).2 ▸ he)]
        simp [hc1]
      rw [show nodeProd T ws word (gadgetNodes T E nm s n i0 ds hin) =
          fun c'' => vertexTensor T.alphabet ws word c'' (copyNode T.L (nm 4 i0 :: ds.map (nm 3))) *
            (vertexTensor T.alphabet ws word c'' (cornerNode (T.L.corner s) (nm 4 i0) hin (nm 8 i0)) *
              (vertexTensor T.alphabet ws word c'' (cornerNode (T.L.corner s) (nm 5 i0) (nm 8 i0) (nm 7 i0)) *
                (vertexTensor T.alphabet ws word c'' (decoderNode (E.dec s n) (nm 6 i0) (nm 5 i0)) *
                  (vertexTensor T.alphabet ws word c'' (vstateNode (E.vnode s n) (nm 0 i0) (nm 6 i0)) *
                    nodeProd T ws word (tailNodes T E s nm (gradeOf E.N (ds.length + 1)) i0 ds) c'')))) from by
        funext c''
        simp only [nodeProd,gadgetNodes,List.map_cons,List.prod_cons]
        ring]
      rw [sumCol_mul_left T.alphabet.dim word _ _ _ (fun c'' e l he => vertexTensor_update T.alphabet ws word c'' _ e l
        (by
          simp only [copyNode,List.map_cons,List.map_map,Function.comp_def,List.mem_cons,List.mem_map]
          rintro (h | ⟨d,hd,h⟩)
          · exact rest3Out _ List.mem_cons_self (h ▸ he)
          · exact rest3Out _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩)) (h ▸ he)))]
      rw [vertexTensor_copyNode T.physical ws word c']
      simp only [List.flatMap_cons,c4,List.singleton_append]
      rfl)]
  have hj : x.val < T.alphabet.dim (T.L.strand s) := by rw [T.dim_strand]; exact x.isLt
  rw [sumCol_copyForce T.alphabet.dim word (T.L.strand s) x.val hj G (ds.map (nm 3)) c1 rootsNd
    (fun f hf => by
      obtain ⟨e,he,rfl⟩ := memRoots f hf
      exact tailWords_root T E word nm s words e he)]
  set cx := (ds.map (nm 3)).foldl (fun c f => Function.update c f [x.val]) c1 with hcx
  -- the values of `cx` off the roots are those of `c`, except the leg of `i_0`
  have cxOff : ∀ r, r ∉ ds.map (nm 3) → r ≠ nm 4 i0 → cx r = c r := by
    intro r h1 h2
    rw [hcx,foldl_update_apply]
    simp [h1,hc1,h2]
  have notRoot : ∀ t d, t < 9 → t ≠ 3 → nm t d ∉ ds.map (nm 3) := by
    intro t d ht h3 h
    obtain ⟨e,_,h⟩ := memRoots _ h
    exact h3 (inj t d 3 e ht (by omega) h).1
  have dropMem : ∀ r ∈ tailDrops nm i0 ds, ∃ d ∈ i0 :: ds, r = nm 0 d ∨ r = nm 1 d := by
    have aux : ∀ (d : ℕ) (es : List ℕ), ∀ r ∈ tailDrops nm d es, ∃ d' ∈ d :: es, r = nm 0 d' ∨ r = nm 1 d' := by
      intro d es
      induction es generalizing d with
      | nil => intro r hr; simp [tailDrops] at hr; exact ⟨d,List.mem_cons_self,Or.inl hr⟩
      | cons e es ih =>
          intro r hr
          simp only [tailDrops,List.mem_cons] at hr
          rcases hr with hr | hr
          · exact ⟨d,List.mem_cons_self,Or.inr hr⟩
          · obtain ⟨d',hd',h⟩ := ih e r hr
            exact ⟨d',List.mem_cons_of_mem d hd',h⟩
    exact aux i0 ds
  have hinNotRoot : hin ∉ ds.map (nm 3) := fun h => by
    obtain ⟨e,he,h⟩ := memRoots _ h
    exact hinOut (by simp only [gadgetInternal,List.mem_cons,List.mem_append,List.mem_map]; exact Or.inr (Or.inl ⟨e,he,h.symm⟩))
  have legSame : ∀ e ∈ ds, cx (nm 4 e) = c (nm 4 e) := fun e he =>
    cxOff _ (notRoot 4 e (by omega) (by omega)) (fun h => i0Out ((inj 4 e 4 i0 (by omega) (by omega) h).2 ▸ he))
  have dropSame : ∀ r ∈ tailDrops nm i0 ds, cx r = c r := by
    intro r hr
    obtain ⟨d,_,h | h⟩ := dropMem r hr <;> subst h
    · exact cxOff _ (notRoot 0 d (by omega) (by omega))
        fun h => absurd (inj 0 d 4 i0 (by omega) (by omega) h).1 (by omega)
    · exact cxOff _ (notRoot 1 d (by omega) (by omega))
        fun h => absurd (inj 1 d 4 i0 (by omega) (by omega) h).1 (by omega)
  rw [hG]
  dsimp only
  rw [rest_value T E ws word nm qne inj s n i0 ds hin hn hgrade nd hinOut more hws wHost wDecLeg wDecIn words x.val a b
      x.isLt cx
    (by rw [hcx,foldl_update_apply]; split_ifs <;> simp [hc1])
    (fun e he => by rw [hcx,foldl_update_apply]; simp [List.mem_map_of_mem he])
    (by rw [cxOff _ hinNotRoot (fun h => hinOut (h ▸ List.mem_cons_self))]; exact ha)
    (by rw [cxOff _ (notRoot 7 i0 (by omega) (by omega)) (ne 7 4 i0 i0 (by omega) (by omega) (Or.inl (by omega)))]; exact hb)
    (fun e he => by rw [legSame e he]; exact legs e he)
    (fun r hr => by rw [dropSame r hr]; exact drops r hr)]
  have h1 : (ds.map fun e => if cx (nm 4 e) = [x.val] then (1 : K') else 0) =
      ds.map fun e => if c (nm 4 e) = [x.val] then (1 : K') else 0 :=
    List.map_congr_left fun e he => by rw [legSame e he]
  have h2 : (tailDrops nm i0 ds).map (fun r => E.vec s 1 x.val (cx r)) =
      (tailDrops nm i0 ds).map (fun r => E.vec s 1 x.val (c r)) :=
    List.map_congr_left fun r hr => by rw [dropSame r hr]
  rw [h1,h2]

end SymPlGH.Record.Direct
