module

public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.NaturalStrip
/-!
# The corner of a degree-two vertex with its stem is the identity

See Section 14. A core vertex `z` of degree two has one black
corner; its root tree is a COPY node with one leg, joined through the chain of strips of its
stem to the corner coupon. Summing the colours of the stem from the root, every strip
contracts to the identity of its old wire (the row and column resolutions of the passage,
Theorem 14.1), and the corner summed over its colour is the host identity
(`Σ_c P_c = Σ_c Q_c = 1`). So the whole stem region is the product of the deltas joining the
two host ribbons of the corner and the two `Y` ribbons of each strip.

* `MagicBlocks.wordBlock_row`: `Σ_i h^W_{j i} = 1`.
* `ReplayTable.sum_cornerEntry`: `Σ_c (P_c)_{a b} = Σ_c (Q_c)_{a b} = [a = b]`.
* `ReplayTable.stem_region`: the stem region of a degree-two vertex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace MagicBlocks

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
  (M : MagicBlocks dim letters n h)

include M in
/-- **Every row of the passage of a word is a resolution of the identity.** -/
theorem wordBlock_row (W : Word) (old : OnWord letters W) (j : ℕ) (hj : j < n) (y' y : List ℕ)
    (v' : Valid dim W y') (v : Valid dim W y) :
    ∑ i : Fin n, block n h W j i.val y' y = if y' = y then 1 else 0 := by
  induction W generalizing j y' y with
  | nil =>
      cases v'; cases v
      simp only [block_nil,ite_true]
      rw [sum_fin_delta_left hj (fun _ => (1 : K))]
  | cons x W ih =>
      cases v' with
      | cons ha' v'' =>
      cases v with
      | cons ha v''' =>
      rename_i a' r' a r
      have oldx : x.1 ∈ letters := old x List.mem_cons_self
      have oldW : OnWord letters W := fun b hb => old b (List.mem_cons_of_mem x hb)
      simp only [block_cons]
      rw [Finset.sum_comm]
      have inner : ∀ k : Fin n, (∑ i : Fin n, h x k.val i.val a' a * block n h W j k.val r' r) =
          (if a' = a then 1 else 0) * block n h W j k.val r' r := by
        intro k
        rw [← Finset.sum_mul,M.row x oldx k.val k.isLt a' a ha' ha]
      simp only [inner]
      rw [← Finset.mul_sum,ih oldW j hj r' r v'' v''']
      by_cases s₁ : a' = a <;> by_cases s₂ : r' = r <;> simp [s₁,s₂]

end MagicBlocks

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The tensor of a corner node is the corner `P` or `Q` entry by the side. -/
theorem vertexTensor_corner (s : Bool) (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (leg hin hout : ℕ) :
    vertexTensor T.alphabet ws word c (cornerNode (T.L.corner s) leg hin hout) =
      (if s then cornerQEntry T.H (c leg ++ (c hin ++ c hout)) else cornerPEntry (c leg ++ (c hin ++ c hout))) := by
  cases s
  · exact vertexTensor_P T ws word c leg hin hout
  · exact vertexTensor_Q T ws word c leg hin hout

/-- **The corners of a shore resolve the host identity**: `Σ_c (P_c)_{a b} = Σ_c (Q_c)_{a b} = [a = b]`
(Theorem 14.1; for `Q` the rows of the Hadamard matrix are orthogonal). -/
theorem sum_cornerEntry (s : Bool) (hq : (T.q : K) ≠ 0) (a b : ℕ) (ha : a < T.q) (hb : b < T.q) :
    ∑ i : Fin (T.alphabet.dim (T.L.strand s)),
      (if s then cornerQEntry T.H [i.val,a,b] else cornerPEntry [i.val,a,b]) = if a = b then 1 else 0 := by
  have e := sum_dim_eq T (T.dim_strand s) (fun i => if s then cornerQEntry T.H [i,a,b] else cornerPEntry [i,a,b])
  beta_reduce at e
  rw [e]
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,cornerPEntry]
    have : ∀ i : Fin T.q, ((if a = i.val then (1 : K) else 0) * if b = i.val then 1 else 0) =
        if i.val = a then (if b = a then 1 else 0) else 0 := by
      intro i
      by_cases h : i.val = a
      · subst h; simp
      · simp [h,Ne.symm h]
    simp only [this]
    rw [sum_fin_eq_ite a (fun _ => if b = a then (1 : K) else 0)]
    by_cases h : a = b
    · subst h; simp [ha]
    · simp [ha,h,Ne.symm h]
  · simp only [↓reduceIte,cornerQEntry]
    have : ∀ i : Fin T.q, (T.q : K)⁻¹ * natEntry T.H a i.val * star (natEntry T.H b i.val) =
        (T.q : K)⁻¹ * (natEntry T.H a i.val * star (natEntry T.H b i.val)) := fun i => by ring
    simp only [this]
    rw [← Finset.mul_sum,row_orth T a b ha hb]
    split_ifs <;> simp [hq]

/-- One strip of a stem summed over its colour on the root side is the identity of its old wire
(the column resolution when the strip reads its leg in on the root side, the row resolution
otherwise, the wire of the strip entering at its `Y out`). -/
theorem sum_strip_root (s : Bool) (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ)
    (r₀ y₁ y₂ next : ℕ) (fromRoot : Bool) (Y : Word) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (distinct : [r₀,y₁,y₂,next].Nodup)
    (wr : word r₀ = [(T.L.strand s,false)]) (wn : word next = [(T.L.strand s,false)])
    (w₁ : word y₁ = Y) (w₂ : word y₂ = Y) (j : ℕ) (cj : c next = [j]) (hj : j < T.q)
    (v₁ : Valid T.alphabet.dim Y (c y₁)) (v₂ : Valid T.alphabet.dim Y (c y₂)) :
    ∑ i : Fin (T.alphabet.dim (T.L.strand s)), vertexTensor T.alphabet ws word (Function.update c r₀ [i.val])
        (if fromRoot then stripNode (T.strip s) r₀ y₁ y₂ next else stripNode (T.strip s) next y₁ y₂ r₀) =
      if c y₂ = c y₁ then 1 else 0 := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3⟩,⟨m1,m2⟩,k1⟩ := distinct
  have u₁ : Function.update c r₀ [0] y₁ = c y₁ := Function.update_of_ne (Ne.symm n1) _ _
  cases fromRoot
  · simp only [Bool.false_eq_true,↓reduceIte]
    have each : ∀ i : Fin (T.alphabet.dim (T.L.strand s)),
        vertexTensor T.alphabet ws word (Function.update c r₀ [i.val]) (stripNode (T.strip s) next y₁ y₂ r₀) =
          wordBlock T.q (T.pass s) Y i.val j (c y₁) (c y₂) := fun i =>
      vertexTensor_strip T ws word _ s next y₁ y₂ r₀ Y j i.val (c y₁) (c y₂) wn wr w₁ w₂
        (by rw [Function.update_of_ne (Ne.symm n3)]; exact cj) (Function.update_self ..)
        (Function.update_of_ne (Ne.symm n1) ..) (Function.update_of_ne (Ne.symm n2) ..)
        (valid_length v₁) (valid_length v₂)
    simp only [each]
    have e := sum_dim_eq T (T.dim_strand s) (fun i => wordBlock T.q (T.pass s) Y i j (c y₁) (c y₂))
    beta_reduce at e
    rw [e,MagicBlocks.wordBlock_column (T.magic s) Y oldY j hj (c y₁) (c y₂) (T.valid_old_dim oldY v₁)
      (T.valid_old_dim oldY v₂)]
    by_cases h : c y₁ = c y₂
    · simp [h]
    · simp [h,Ne.symm h]
  · simp only [↓reduceIte]
    have each : ∀ i : Fin (T.alphabet.dim (T.L.strand s)),
        vertexTensor T.alphabet ws word (Function.update c r₀ [i.val]) (stripNode (T.strip s) r₀ y₁ y₂ next) =
          wordBlock T.q (T.pass s) Y j i.val (c y₁) (c y₂) := fun i =>
      vertexTensor_strip T ws word _ s r₀ y₁ y₂ next Y i.val j (c y₁) (c y₂) wr wn w₁ w₂
        (Function.update_self ..) (by rw [Function.update_of_ne (Ne.symm n3)]; exact cj)
        (Function.update_of_ne (Ne.symm n1) ..) (Function.update_of_ne (Ne.symm n2) ..)
        (valid_length v₁) (valid_length v₂)
    simp only [each]
    have e := sum_dim_eq T (T.dim_strand s) (fun i => wordBlock T.q (T.pass s) Y j i (c y₁) (c y₂))
    beta_reduce at e
    rw [e,MagicBlocks.wordBlock_row (T.magic s) Y oldY j hj (c y₁) (c y₂) (T.valid_old_dim oldY v₁)
      (T.valid_old_dim oldY v₂)]
    by_cases h : c y₁ = c y₂
    · simp [h]
    · simp [h,Ne.symm h]

/-- The legs of a link chain headed by a link start with the previous leg. -/
theorem linkLegs_cons (prev y₁ y₂ next : ℕ) (fr : Bool) (rest : List StripLink) :
    linkLegs prev ((y₁,y₂,next,fr) :: rest) = prev :: linkLegs next rest := rfl

/-- The previous leg is a leg of the chain. -/
theorem head_mem_linkLegs (prev : ℕ) : ∀ links : List StripLink, prev ∈ linkLegs prev links
  | [] => List.mem_singleton_self _
  | (_,_,_,_) :: _ => List.mem_cons_self

/-- The end of a link chain is one of its legs. -/
theorem linkEnd_mem (prev : ℕ) : ∀ links : List StripLink, linkEnd prev links ∈ linkLegs prev links
  | [] => List.mem_singleton_self _
  | (_,_,next,_) :: rest => List.mem_cons_of_mem _ (linkEnd_mem next rest)

/-- Every port of a link node is a leg or a `y`-name of the chain. -/
theorem linkNodes_ports (label prev : ℕ) : ∀ (links : List StripLink), ∀ v ∈ linkNodes label prev links,
    ∀ p ∈ v.2, p.1 ∈ linkLegs prev links ∨ p.1 ∈ links.flatMap fun l => [l.1,l.2.1]
  | [], v, hv => absurd hv List.not_mem_nil
  | (y₁,y₂,next,fr) :: rest, v, hv => by
      intro p hp
      simp only [linkNodes,List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases fr <;> simp only [Bool.false_eq_true,↓reduceIte,stripNode,List.mem_cons,List.not_mem_nil,
          or_false] at hp <;> rcases hp with rfl | rfl | rfl | rfl <;> simp [linkLegs,head_mem_linkLegs]
      · rcases linkNodes_ports label next rest v hv p hp with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; simp only [List.flatMap_cons,List.mem_append]; exact Or.inr h

/-- **The stem of a degree-two vertex** (Section 14): the chain of strips from a root leg `r₀` (summed
freely, the root tree of `z` having one leg) to the corner coupon `(a → b)` of the shore `s`,
summed over all its leg ribbons, is the product of the deltas `[a = b]` of the host and
`[y₂ = y₁]` of the wire of every strip. -/
theorem stem_region (s : Bool) (hq : (T.q : K) ≠ 0) (ws : WordProgram) (word : ℕ → Word) (a b : ℕ)
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) :
    ∀ (links : List StripLink) (r₀ : ℕ) (c : ℕ → List ℕ),
      (a :: b :: (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1])).Nodup →
      ChainWords word T.oldLetters T.letterPath (T.L.strand s) r₀ links →
      Valid T.alphabet.dim (word a) (c a) → Valid T.alphabet.dim (word b) (c b) →
      (∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) →
      regionValue T.alphabet ws word (linkLegs r₀ links)
          (linkNodes (T.strip s) r₀ links ++ [cornerNode (T.L.corner s) (linkEnd r₀ links) a b]) c =
        (if c a = c b then 1 else 0) * (links.map fun l => if c l.2.1 = c l.1 then (1 : K) else 0).prod := by
  intro links
  induction links with
  | nil =>
      intro r₀ c nd cw va vb _
      simp only [linkLegs,List.flatMap_nil,List.append_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,not_or,List.nodup_nil,and_true] at nd
      obtain ⟨⟨ab,ar⟩,br⟩ := nd
      have wr : word r₀ = [(T.L.strand s,false)] := cw.1 r₀ (List.mem_singleton_self _)
      obtain ⟨a₀,ca,ha⟩ := valid_single T.alphabet.dim (wa ▸ va)
      obtain ⟨b₀,cb,hb⟩ := valid_single T.alphabet.dim (wb ▸ vb)
      rw [dim_host] at ha hb
      unfold regionValue
      simp only [linkLegs,linkNodes,linkEnd,List.nil_append,sumCol,wr,sumOver,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,vertexTensor_corner,Function.update_apply,ar,br.1,
        ↓reduceIte,ca,cb,List.singleton_append,List.cons_append,List.nil_append]
      rw [sum_cornerEntry T s hq a₀ b₀ ha hb]
      by_cases h : a₀ = b₀
      · subst h; simp
      · simp [h]
  | cons link rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := link
      intro r₀ c nd cw va vb vl
      rw [linkLegs_cons] at nd ⊢
      set J := linkLegs next rest with hJ
      set F := rest.flatMap fun l => [l.1,l.2.1] with hF
      simp only [List.flatMap_cons,List.cons_append,List.singleton_append,List.nil_append] at nd
      rw [← hF] at nd
      obtain ⟨aN,bN,rN,ndJ⟩ : a ∉ b :: r₀ :: (J ++ y₁ :: y₂ :: F) ∧ b ∉ r₀ :: (J ++ y₁ :: y₂ :: F) ∧
          r₀ ∉ J ++ y₁ :: y₂ :: F ∧ (J ++ y₁ :: y₂ :: F).Nodup := by
        simp only [List.nodup_cons] at nd
        exact ⟨nd.1,nd.2.1,nd.2.2.1,nd.2.2.2⟩
      obtain ⟨Jnd,Ynd,dis⟩ := List.nodup_append.mp ndJ
      have y₁J : y₁ ∉ J := fun h => dis y₁ h y₁ List.mem_cons_self rfl
      have y₂J : y₂ ∉ J := fun h => dis y₂ h y₂ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have nextJ : next ∈ J := head_mem_linkLegs next rest
      have rJ : r₀ ∉ J := fun h => rN (List.mem_append_left _ h)
      have rF : r₀ ∉ F := fun h => rN (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      have ry₁ : r₀ ≠ y₁ := fun h => rN (List.mem_append_right _ (h ▸ List.mem_cons_self))
      have ry₂ : r₀ ≠ y₂ := fun h => rN (List.mem_append_right _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      have ra : r₀ ≠ a := fun h => aN (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have rb : r₀ ≠ b := fun h => bN (h ▸ List.mem_cons_self)
      have y₁₂ : y₁ ≠ y₂ := fun h => (List.nodup_cons.mp Ynd).1 (h ▸ List.mem_cons_self)
      have ny₁ : next ≠ y₁ := fun h => y₁J (h ▸ nextJ)
      have ny₂ : next ≠ y₂ := fun h => y₂J (h ▸ nextJ)
      have rn : r₀ ≠ next := fun h => rJ (h ▸ nextJ)
      have ndIH : (a :: b :: (J ++ F)).Nodup :=
        nd.sublist ((((List.Sublist.append (List.Sublist.refl J)
          (((List.Sublist.refl F).cons y₂).cons y₁)).cons r₀).cons_cons b).cons_cons a)
      have cwRest : ChainWords word T.oldLetters T.letterPath (T.L.strand s) next rest :=
        ⟨fun e he => cw.1 e (List.mem_cons_of_mem _ he),fun l hl => cw.2 l (List.mem_cons_of_mem _ hl)⟩
      have wr : word r₀ = [(T.L.strand s,false)] := cw.1 r₀ List.mem_cons_self
      have wn : word next = [(T.L.strand s,false)] := cw.1 next (List.mem_cons_of_mem _ nextJ)
      obtain ⟨w₂,oldY,-⟩ := cw.2 (y₁,y₂,next,fr) List.mem_cons_self
      obtain ⟨v₁,v₂⟩ := vl (y₁,y₂,next,fr) List.mem_cons_self
      have step := ih next c ndIH cwRest va vb fun l hl => vl l (List.mem_cons_of_mem _ hl)
      rw [regionValue_perm_internal T.alphabet ws word _ (List.perm_append_singleton r₀ J).symm
        (List.nodup_cons.mpr ⟨rJ,Jnd⟩)]
      unfold regionValue
      rw [sumCol_append]
      have away : ∀ v ∈ linkNodes (T.strip s) next rest ++ [cornerNode (T.L.corner s) (linkEnd next rest) a b],
          r₀ ∉ v.2.map Prod.fst := by
        intro v hv hp
        obtain ⟨p,hp',hpr⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hv with hv | hv
        · rcases linkNodes_ports _ next rest v hv p hp' with h | h
          · exact rJ (hpr ▸ h)
          · exact rF (hpr ▸ h)
        · simp only [List.mem_singleton] at hv
          subst hv
          simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
          rcases hp' with h | h | h
          · rw [h] at hpr; exact rJ (hpr ▸ linkEnd_mem next rest)
          · rw [h] at hpr; exact ra hpr.symm
          · rw [h] at hpr; exact rb hpr.symm
      rw [show ((if c a = c b then 1 else 0) * (((y₁,y₂,next,fr) :: rest).map fun l =>
            if c l.2.1 = c l.1 then (1 : K) else 0).prod) =
          (if c y₂ = c y₁ then (1 : K) else 0) * ((if c a = c b then 1 else 0) *
            (rest.map fun l => if c l.2.1 = c l.1 then (1 : K) else 0).prod) by
        simp only [List.map_cons,List.prod_cons]; ring]
      rw [← step]
      unfold regionValue
      rw [← sumCol_const_mul]
      refine sumCol_congr T.alphabet.dim word J Jnd _ _ c fun c₁ v₁' out₁ => ?_
      obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim (wn ▸ v₁' next nextJ)
      rw [dim_strand] at hj
      rw [sumCol_cons_single T.alphabet.dim word r₀ (T.L.strand s) wr]
      simp only [sumCol]
      have restSame : ∀ i : ℕ, ((linkNodes (T.strip s) next rest ++
          [cornerNode (T.L.corner s) (linkEnd next rest) a b]).map
            (vertexTensor T.alphabet ws word (Function.update c₁ r₀ [i]))).prod =
          ((linkNodes (T.strip s) next rest ++ [cornerNode (T.L.corner s) (linkEnd next rest) a b]).map
            (vertexTensor T.alphabet ws word c₁)).prod := fun i =>
        prod_update T.alphabet ws word _ c₁ r₀ [i] away
      simp only [linkNodes,linkEnd,List.cons_append,List.map_cons,List.prod_cons,restSame]
      rw [← Finset.sum_mul]
      have strip := sum_strip_root T s ws word c₁ r₀ y₁ y₂ next fr (word y₁) oldY
        (by simp [ry₁,ry₂,rn,y₁₂,Ne.symm ny₁,Ne.symm ny₂]) wr wn rfl w₂ j cj hj
        (by rw [out₁ y₁ y₁J]; exact v₁) (by rw [out₁ y₂ y₂J]; exact v₂)
      rw [strip,out₁ y₁ y₁J,out₁ y₂ y₂J]

/-- Two corners of one shore in a row: `Σ_m E_i(a, m) E_j(m, b) = [i = j] E_i(a, b)`. -/
theorem corner_pair_sum (s : Bool) (i j a b : ℕ) (hi : i < T.q) (hj : j < T.q) (X : K) :
    ∑ m : Fin (T.alphabet.dim T.L.host),
      (if s then cornerQEntry T.H [i,a,m.val] else cornerPEntry [i,a,m.val]) *
        ((if s then cornerQEntry T.H [j,m.val,b] else cornerPEntry [j,m.val,b]) * X) =
      if i = j then (if s then cornerQEntry T.H [i,a,b] else cornerPEntry [i,a,b]) * X else 0 := by
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,cornerPEntry]
    have hiH : i < T.alphabet.dim T.L.host := by rw [dim_host]; exact hi
    rw [sum_fin_single i hiH _ fun m hm => by simp [hm]]
    by_cases h : i = j
    · subst h; simp
    · simp [h,Ne.symm h]
  · simp only [↓reduceIte]
    exact qq_sum T i j a b hi hj X

/-- A list headed by `i` with a concatenated tail is constant exactly when both parts are constant
with `i`. -/
theorem allEqual_cons_append (i : ℕ) (u v : List ℕ) :
    AllEqual (i :: (u ++ v)) ↔ AllEqual (i :: u) ∧ AllEqual (i :: v) := by
  unfold AllEqual
  constructor
  · intro h
    exact ⟨fun a ha b hb => h a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto),
      fun a ha b hb => h a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)⟩
  · rintro ⟨h₁,h₂⟩ a ha b hb
    have key : ∀ z ∈ i :: (u ++ v), z = i := by
      intro z hz
      simp only [List.mem_cons,List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · rfl
      · exact h₁ z (List.mem_cons_of_mem _ hz) i List.mem_cons_self
      · exact h₂ z (List.mem_cons_of_mem _ hz) i List.mem_cons_self
    rw [key a ha,key b hb]

/-- **Two adjacent corners of one shore fuse their root trees** (Lemma 14.8: the connection
between the two root trees is bare and COPY fuses them). The COPY nodes on `ℓ₁ :: X₁` and
`ℓ₂ :: X₂` with the corners `(ℓ₁; a → h)` and `(ℓ₂; h → b)` of the shore `s` equal the COPY node
on `ℓ₁ :: (X₁ ++ X₂)` with the corner `(ℓ₁; a → b)` (`P_i P_j = [i = j] P_i`, `Q_i Q_j = [i = j] Q_i`). -/
theorem fuse_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (w₂ : word ℓ₂ = [(T.L.strand s,false)])
    (wh : word h = [(T.L.host,false)]) (c : ℕ → List ℕ)
    (va : Valid T.alphabet.dim (word a) (c a)) (vb : Valid T.alphabet.dim (word b) (c b))
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) :
    regionValue T.alphabet ws word [ℓ₁,ℓ₂,h]
        [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
          cornerNode (T.L.corner s) ℓ₂ h b] c =
      regionValue T.alphabet ws word [ℓ₁]
        [copyNode T.L (ℓ₁ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₁ a b] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨m1,m2,m3⟩,⟨k1,k2⟩,l1⟩ := distinct
  obtain ⟨a₀,ca,ha⟩ := valid_single T.alphabet.dim (wa ▸ va)
  obtain ⟨b₀,cb,hb⟩ := valid_single T.alphabet.dim (wb ▸ vb)
  have keepX : ∀ (X : List ℕ), (∀ e ∈ X, e ∉ [ℓ₁,ℓ₂,h]) → ∀ c' : ℕ → List ℕ,
      (∀ e, e ≠ ℓ₁ → e ≠ ℓ₂ → e ≠ h → c' e = c e) → X.flatMap c' = X.flatMap c := by
    intro X hX c' hc
    refine List.flatMap_congr fun e he => hc e ?_ ?_ ?_ <;> intro h' <;> exact hX e he (by simp [h'])
  have ap₁ : ∀ e ∈ X₁, e ∉ [ℓ₁,ℓ₂,h] := fun e he => apart e (List.mem_append_left _ he)
  have ap₂ : ∀ e ∈ X₂, e ∉ [ℓ₁,ℓ₂,h] := fun e he => apart e (List.mem_append_right _ he)
  unfold regionValue
  simp only [sumCol,w₁,w₂,wh,sumOver,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    vertexTensor_corner,vertexTensor_copyNode T.physical,List.flatMap_cons,Function.update_apply,
    n1,n2,n3,n4,m1,m2,m3,k1,k2,l1.1,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm m1,Ne.symm m2,
    Ne.symm m3,Ne.symm k1,Ne.symm k2,Ne.symm l1.1,↓reduceIte,ca,cb,List.singleton_append,List.cons_append,
    List.nil_append]
  have f₁ : ∀ (i x m : List ℕ), X₁.flatMap (Function.update (Function.update (Function.update c ℓ₁ i) ℓ₂ x) h m) =
      X₁.flatMap c := fun i x m => keepX X₁ ap₁ _ fun e e1 e2 e3 => by
    rw [Function.update_of_ne e3,Function.update_of_ne e2,Function.update_of_ne e1]
  have f₂ : ∀ (i x m : List ℕ), X₂.flatMap (Function.update (Function.update (Function.update c ℓ₁ i) ℓ₂ x) h m) =
      X₂.flatMap c := fun i x m => keepX X₂ ap₂ _ fun e e1 e2 e3 => by
    rw [Function.update_of_ne e3,Function.update_of_ne e2,Function.update_of_ne e1]
  have f₃ : ∀ (i : List ℕ), (X₁ ++ X₂).flatMap (Function.update c ℓ₁ i) = (X₁ ++ X₂).flatMap c := fun i =>
    keepX (X₁ ++ X₂) apart _ fun e e1 _ _ => by rw [Function.update_of_ne e1]
  simp only [f₁,f₂,f₃]
  have lt : ∀ i : Fin (T.alphabet.dim (T.L.strand s)), i.val < T.q := fun i => (dim_strand T s) ▸ i.isLt
  have inner : ∀ i x : Fin (T.alphabet.dim (T.L.strand s)),
      (∑ m : Fin (T.alphabet.dim T.L.host),
        (if AllEqual (i.val :: X₁.flatMap c) then (1 : K) else 0) *
          ((if AllEqual (x.val :: X₂.flatMap c) then 1 else 0) *
            ((if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
              (if s then cornerQEntry T.H [x.val,m.val,b₀] else cornerPEntry [x.val,m.val,b₀])))) =
        if i.val = x.val then (if AllEqual (i.val :: (X₁ ++ X₂).flatMap c) then (1 : K) else 0) *
          (if s then cornerQEntry T.H [i.val,a₀,b₀] else cornerPEntry [i.val,a₀,b₀]) else 0 := by
    intro i x
    have re := corner_pair_sum T s i.val x.val a₀ b₀ (lt i) (lt x)
      ((if AllEqual (i.val :: X₁.flatMap c) then (1 : K) else 0) * (if AllEqual (x.val :: X₂.flatMap c) then 1 else 0))
    rw [show (∑ m : Fin (T.alphabet.dim T.L.host),
        (if AllEqual (i.val :: X₁.flatMap c) then (1 : K) else 0) *
          ((if AllEqual (x.val :: X₂.flatMap c) then 1 else 0) *
            ((if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
              (if s then cornerQEntry T.H [x.val,m.val,b₀] else cornerPEntry [x.val,m.val,b₀])))) =
        ∑ m : Fin (T.alphabet.dim T.L.host),
          (if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
            ((if s then cornerQEntry T.H [x.val,m.val,b₀] else cornerPEntry [x.val,m.val,b₀]) *
              ((if AllEqual (i.val :: X₁.flatMap c) then (1 : K) else 0) *
                (if AllEqual (x.val :: X₂.flatMap c) then 1 else 0))) from
      Finset.sum_congr rfl fun m _ => by ring,re]
    by_cases same : i.val = x.val
    · rw [← same]
      simp only [↓reduceIte,List.flatMap_append,allEqual_cons_append]
      by_cases h₁ : AllEqual (i.val :: X₁.flatMap c) <;> by_cases h₂ : AllEqual (i.val :: X₂.flatMap c) <;>
        simp [h₁,h₂]
    · simp [same]
  simp only [inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_single i.val i.isLt _ fun x hx => by simp [Ne.symm hx]]
  simp

end ReplayTable

end SymPlGH.Record.Direct
