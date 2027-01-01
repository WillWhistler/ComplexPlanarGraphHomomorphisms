module

public import SymPlGH.Even.Direct.CornerLaws

/-!
# Moving a strip through a COPY vertex on the drawing

Lemma 14.7, bent form: a passage on one leg of a COPY
vertex equals the passage of the same word visiting all other legs in their order. On the
drawing: the COPY node on `e₀ :: others` with the strip of `Y` from `e₀` to the leg `e`
(reading `y`, writing `y'`) is replaced by the COPY node on `e :: fs` and a chain of strips,
the `k`-th strip from the leg `others[k]` to the new leg `fs[k]`, the `Y` ribbon threading the
strips in order from `y` to `y'` (`stripChain`).

* `ReplayTable.regionValue_stripChain`: a chain of strips whose COPY-side legs carry one colour
  `j` contracts to `chainBlockR` (the sequential passage read from its output, `PassageAlgebra.lean`).
* `regionValue_copyForce`: summing COPY legs that are otherwise free sets them to the colour of
  a fixed leg.
* `ReplayTable.copyPassage_region`: **(Section 14) on the drawing**, ratio 1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A chain of strips: the `Y` ribbon enters at `yIn` and leaves each strip `(o, f, w)` (leg in
`o`, leg out `f`) on `w`, which the next strip reads. -/
def stripChain (label : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List MacroVertex
  | _, [] => []
  | yIn, (o,f,w) :: rest => stripNode label o yIn w f :: stripChain label w rest

/-- The `Y` ribbon that leaves the chain. -/
def chainOut : ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | yIn, [] => yIn
  | _, (_,_,w) :: rest => chainOut w rest

/-- The internal `Y` ribbons of a chain: every output but the last. -/
def chainMiddles : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | [_] => []
  | (_,_,w) :: t :: rest => w :: chainMiddles (t :: rest)

/-- The ribbon names of a chain. -/
def chainNames (ts : List (ℕ × ℕ × ℕ)) : List ℕ := ts.flatMap fun t => [t.1,t.2.1,t.2.2]

/-- The middles of a chain are chain names. -/
theorem chainMiddles_sub : ∀ ts : List (ℕ × ℕ × ℕ), ∀ e ∈ chainMiddles ts, e ∈ chainNames ts
  | [], _, h => absurd h List.not_mem_nil
  | [_], _, h => absurd h List.not_mem_nil
  | (o,f,w) :: t :: rest, e, h => by
      simp only [chainMiddles,List.mem_cons] at h
      rcases h with rfl | h
      · simp [chainNames]
      · have := chainMiddles_sub (t :: rest) e h
        simp only [chainNames,List.flatMap_cons,List.mem_append] at this ⊢
        exact Or.inr this

/-- The output of a chain is its input or a chain name. -/
theorem chainOut_mem : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), chainOut yIn ts = yIn ∨ chainOut yIn ts ∈ chainNames ts
  | _, [] => Or.inl rfl
  | _, (o,f,w) :: rest => by
      rcases chainOut_mem w rest with h | h
      · right; simp [chainOut,h,chainNames]
      · right
        simp only [chainOut,chainNames,List.flatMap_cons,List.mem_append] at h ⊢
        exact Or.inr h

/-- The chain names of a list headed by a triple are its three names followed by the rest. -/
theorem chainNames_cons (o f w : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    chainNames ((o,f,w) :: rest) = o :: f :: w :: chainNames rest := by
  simp [chainNames]

/-- The output of a nonempty chain is a chain name. -/
theorem chainOut_mem_cons (yIn : ℕ) (t : ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    chainOut yIn (t :: rest) ∈ chainNames (t :: rest) := by
  obtain ⟨o,f,w⟩ := t
  rcases chainOut_mem w rest with h | h
  · simp [chainOut,h,chainNames]
  · simp only [chainOut,chainNames,List.flatMap_cons,List.mem_append] at h ⊢
    exact Or.inr h

/-- Every middle of a chain is the output of one of its triples. -/
theorem chainMiddles_out : ∀ (ts : List (ℕ × ℕ × ℕ)), ∀ e ∈ chainMiddles ts, ∃ t ∈ ts, e = t.2.2
  | [], _, h => absurd h List.not_mem_nil
  | [_], _, h => absurd h List.not_mem_nil
  | (o,f,w) :: t :: rest, e, h => by
      simp only [chainMiddles,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨(o,f,e),List.mem_cons_self,rfl⟩
      · obtain ⟨t',ht',rfl⟩ := chainMiddles_out (t :: rest) e h
        exact ⟨t',List.mem_cons_of_mem _ ht',rfl⟩

/-- The output of a nonempty chain is the output of one of its triples. -/
theorem chainOut_out : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ts ≠ [] → ∃ t ∈ ts, chainOut yIn ts = t.2.2
  | _, [], h => absurd rfl h
  | _, [(o,f,w)], _ => ⟨(o,f,w),List.mem_cons_self,rfl⟩
  | _, (o,f,w) :: t :: rest, _ => by
      obtain ⟨t',ht',eq⟩ := chainOut_out w (t :: rest) (List.cons_ne_nil _ _)
      exact ⟨t',List.mem_cons_of_mem _ ht',eq⟩

/-- Distinct chain names give distinct new names. -/
theorem chain_outs_nodup : ∀ (ts : List (ℕ × ℕ × ℕ)), (chainNames ts).Nodup → (ts.map (·.2.1)).Nodup
  | [], _ => List.nodup_nil
  | (o,f,w) :: rest, nd => by
      rw [chainNames_cons] at nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      obtain ⟨-,⟨-,fN⟩,-,ndN⟩ := nd
      refine List.nodup_cons.mpr ⟨fun h => fN ?_,chain_outs_nodup rest ndN⟩
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
      simp only at eq
      rw [← eq]
      exact List.mem_flatMap.mpr ⟨t,ht,by simp⟩

/-- The three names of a triple of a chain are chain names. -/
theorem mem_chainNames {ts : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} (ht : t ∈ ts) :
    t.1 ∈ chainNames ts ∧ t.2.1 ∈ chainNames ts ∧ t.2.2 ∈ chainNames ts :=
  ⟨List.mem_flatMap.mpr ⟨t,ht,by simp⟩,List.mem_flatMap.mpr ⟨t,ht,by simp⟩,List.mem_flatMap.mpr ⟨t,ht,by simp⟩⟩

/-- The legs in, the legs out and the `Y` ribbons of a chain with distinct names are apart. -/
theorem chain_apart : ∀ (ts : List (ℕ × ℕ × ℕ)), (chainNames ts).Nodup →
    ∀ t ∈ ts, ∀ t' ∈ ts, t.1 ≠ t'.2.1 ∧ t.1 ≠ t'.2.2 ∧ t.2.1 ≠ t'.2.2
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | (o,f,w) :: rest, nd => by
      rw [chainNames_cons] at nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      obtain ⟨⟨of,ow,oN⟩,⟨fw,fN⟩,wN,ndN⟩ := nd
      intro t ht t' ht'
      rcases List.mem_cons.mp ht with rfl | ht <;> rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨of,ow,fw⟩
      · obtain ⟨-,n2,n3⟩ := mem_chainNames ht'
        exact ⟨fun h => oN (by simp only at h; rw [h]; exact n2),fun h => oN (by simp only at h; rw [h]; exact n3),
          fun h => fN (by simp only at h; rw [h]; exact n3)⟩
      · obtain ⟨n1,n2,-⟩ := mem_chainNames ht
        exact ⟨fun h => fN (by simp only at h; rw [← h]; exact n1),fun h => wN (by simp only at h; rw [← h]; exact n1),
          fun h => wN (by simp only at h; rw [← h]; exact n2)⟩
      · exact chain_apart rest ndN t ht t' ht'

section Force

variable {K : Type} [CommRing K]

/-- The column sum of the zero function is zero. -/
theorem sumCol_zero (dim : ℕ → ℕ) (word : ℕ → Word) (es : List ℕ) (c : ℕ → List ℕ) :
    sumCol dim word es (fun _ => (0 : K)) c = 0 := by
  have := sumCol_const_mul dim word es (0 : K) (fun _ => 1) c
  simpa using this

/-- Folding updates to `v` over a list sets the listed names to `v` and keeps the rest. -/
theorem foldl_update_apply (fs : List ℕ) (v : List ℕ) :
    ∀ (c : ℕ → List ℕ) (x : ℕ), (fs.foldl (fun c f => Function.update c f v) c) x = if x ∈ fs then v else c x := by
  induction fs with
  | nil => intro c x; simp
  | cons f rest ih =>
      intro c x
      simp only [List.foldl_cons,ih,List.mem_cons]
      by_cases hx : x ∈ rest
      · simp [hx]
      · by_cases hf : x = f
        · subst hf; simp
        · simp [hx,hf,Function.update_of_ne hf]

/-- **COPY legs that are otherwise free take the colour of a fixed leg**: summing the legs `fs`
(one letter of dimension `n` each) against the COPY entry `[all of j, fs equal]` sets them to
`j`. -/
theorem sumCol_copyForce (dim : ℕ → ℕ) (word : ℕ → Word) (x j : ℕ) (hj : j < dim x)
    (G : (ℕ → List ℕ) → K) :
    ∀ (fs : List ℕ) (c : ℕ → List ℕ), fs.Nodup → (∀ f ∈ fs, word f = [(x,false)]) →
      sumCol dim word fs (fun c' => (if AllEqual (j :: fs.flatMap c') then 1 else 0) * G c') c =
        G (fs.foldl (fun c f => Function.update c f [j]) c) := by
  intro fs
  induction fs with
  | nil => intro c _ _; simp [sumCol,AllEqual]
  | cons f rest ih =>
      intro c nd words
      have fresh := (List.nodup_cons.mp nd).1
      have ndRest := (List.nodup_cons.mp nd).2
      rw [sumCol_cons_single dim word f x (words f List.mem_cons_self)]
      rw [sum_fin_single j hj _ fun i hi => ?_]
      · simp only [List.foldl_cons]
        rw [← ih (Function.update c f [j]) ndRest fun f' h => words f' (List.mem_cons_of_mem f h)]
        refine sumCol_congr dim word rest ndRest _ _ _ fun c' _ outside => ?_
        have cf : c' f = [j] := by rw [outside f fresh,Function.update_self]
        have iff : AllEqual (j :: j :: rest.flatMap c') ↔ AllEqual (j :: rest.flatMap c') := by
          rw [allEqual_cons_of_mem List.mem_cons_self]
          simp
        simp only [List.flatMap_cons,cf,List.singleton_append,List.cons_append,List.nil_append,iff]
      · refine (sumCol_congr dim word rest ndRest _ (fun _ => (0 : K)) _ fun c' _ outside => ?_).trans
          (sumCol_zero dim word rest _)
        have cf : c' f = [i.val] := by rw [outside f fresh,Function.update_self]
        have no : ¬AllEqual (j :: i.val :: rest.flatMap c') := by
          rw [allEqual_cons_of_mem List.mem_cons_self]
          simp [Ne.symm hi]
        simp only [List.flatMap_cons,cf,List.singleton_append,List.cons_append,List.nil_append,no,↓reduceIte,zero_mul]

/-- Flattening singleton colourings is mapping their single entries. -/
theorem flatMap_singletons (c : ℕ → List ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)), (∀ t ∈ ts, ∃ col, c t.1 = [col]) →
      (ts.map (·.1)).flatMap c = ts.map fun t => (c t.1).headD 0
  | [], _ => rfl
  | t :: rest, h => by
      obtain ⟨col,hc⟩ := h t List.mem_cons_self
      simp only [List.map_cons,List.flatMap_cons,hc,List.headD_cons,List.singleton_append]
      rw [flatMap_singletons c rest fun t' ht => h t' (List.mem_cons_of_mem t ht)]

/-- A list headed by `i, c` is constant exactly when `c = i` and every later entry is `i`. -/
theorem allEqual_cons_cons (i c : ℕ) (cs : List ℕ) : AllEqual (i :: c :: cs) ↔ c = i ∧ ∀ d ∈ cs, d = i := by
  constructor
  · intro all
    exact ⟨all c (by simp) i (by simp),fun d hd => all d (by simp [hd]) i (by simp)⟩
  · rintro ⟨hc,all⟩ a ha b hb
    have key : ∀ z ∈ i :: c :: cs, z = i := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with hz | hz | hz
      · exact hz
      · rw [hz,hc]
      · exact all z hz
    rw [key a ha,key b hb]

end Force

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A chain of strips** (the right side of Lemma 14.7): when the legs out of all strips carry
the colour `j`, the chain contracts over its internal `Y` ribbons to the sequential inverse passage
`chainBlockR` of `Y` through the legs in, in order, from the output `yIn` to the input at the end. -/
theorem regionValue_stripChain (s : Bool) (ws : WordProgram) (word : ℕ → Word) (Y : Word)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters) (j : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ) (c : ℕ → List ℕ), ts ≠ [] → (yIn :: chainNames ts).Nodup →
      (∀ t ∈ ts, word t.1 = [(T.L.strand s,false)] ∧ word t.2.1 = [(T.L.strand s,false)] ∧ word t.2.2 = Y) →
      word yIn = Y → (∀ t ∈ ts, c t.2.1 = [j]) → (∀ t ∈ ts, ∃ col, c t.1 = [col]) →
      Valid T.alphabet.dim Y (c yIn) → Valid T.alphabet.dim Y (c (chainOut yIn ts)) →
      regionValue T.alphabet ws word (chainMiddles ts) (stripChain (T.strip s) yIn ts) c =
        MagicBlocks.chainBlockR T.old.dim T.q (T.pass s) Y j (ts.map fun t => (c t.1).headD 0) (c yIn) (c (chainOut yIn ts)) := by
  intro ts yIn c
  induction ts generalizing yIn c with
  | nil => intro h; exact absurd rfl h
  | cons t rest ih =>
      obtain ⟨o,f,w⟩ := t
      intro _ nd words wIn cf co vIn vOut
      obtain ⟨col,hcol⟩ := co _ List.mem_cons_self
      obtain ⟨wo,wf,ww⟩ := words _ List.mem_cons_self
      have cfj : c f = [j] := cf _ List.mem_cons_self
      cases rest with
      | nil =>
          simp only [chainMiddles,stripChain,chainOut,regionValue,sumCol,List.map_cons,List.map_nil,
            List.prod_cons,List.prod_nil,mul_one] at vOut ⊢
          rw [vertexTensor_strip T ws word c s o yIn w f Y col j (c yIn) (c w) wo wf wIn ww hcol cfj rfl rfl
            (valid_length vIn) (valid_length vOut)]
          simp only [hcol,List.headD,MagicBlocks.chainBlockR]
          rw [← MagicBlocks.sumOver_delta T.old.dim Y (c w) (T.valid_old_dim oldY vOut)
            (fun m => wordBlock T.q (T.pass s) Y j col (c yIn) m)]
          refine sumOver_congr _ _ fun m _ => ?_
          by_cases e : m = c w
          · simp [e]
          · simp [e,Ne.symm e]
      | cons t₂ rest₂ =>
          rw [chainNames_cons] at nd
          simp only [List.nodup_cons,List.mem_cons,not_or] at nd
          obtain ⟨⟨yo,yf,yw,yN⟩,⟨of,ow,oN⟩,⟨fw,fN⟩,wN,ndN⟩ := nd
          have middles : chainMiddles ((o,f,w) :: t₂ :: rest₂) = w :: chainMiddles (t₂ :: rest₂) := rfl
          have chain : stripChain (T.strip s) yIn ((o,f,w) :: t₂ :: rest₂) =
              stripNode (T.strip s) o yIn w f :: stripChain (T.strip s) w (t₂ :: rest₂) := rfl
          have out : chainOut yIn ((o,f,w) :: t₂ :: rest₂) = chainOut w (t₂ :: rest₂) := rfl
          rw [middles,chain,out]
          rw [out] at vOut
          have outMem := chainOut_mem_cons w t₂ rest₂
          have outW : chainOut w (t₂ :: rest₂) ≠ w := fun h => wN (h ▸ outMem)
          have away : ∀ e ∈ chainMiddles (t₂ :: rest₂), e ∉ (stripNode (T.strip s) o yIn w f).2.map Prod.fst := by
            intro e he hp
            have inN := chainMiddles_sub _ e he
            simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> first | exact oN inN | exact yN inN | exact wN inN | exact fN inN
          unfold regionValue
          simp only [sumCol,ww,List.map_cons,List.prod_cons]
          conv_rhs => rw [MagicBlocks.chainBlockR,hcol,List.headD_cons,← sumOver_old_dim T Y oldY]
          refine sumOver_congr _ _ fun m vm => ?_
          rw [sumCol_mul_left T.alphabet.dim word _ _ _ (fun c' e l he =>
            vertexTensor_update T.alphabet ws word c' _ e l (away e he))]
          rw [vertexTensor_strip T ws word _ s o yIn w f Y col j (c yIn) m wo wf wIn ww
            (by rw [Function.update_of_ne ow]; exact hcol)
            (by rw [Function.update_of_ne fw]; exact cfj)
            (by rw [Function.update_of_ne yw]) (by rw [Function.update_self])
            (valid_length vIn) (valid_length vm)]
          have restWords : ∀ t ∈ t₂ :: rest₂, word t.1 = [(T.L.strand s,false)] ∧ word t.2.1 = [(T.L.strand s,false)] ∧
              word t.2.2 = Y := fun t ht => words t (List.mem_cons_of_mem _ ht)
          have notW : ∀ t ∈ t₂ :: rest₂, t.1 ≠ w ∧ t.2.1 ≠ w := by
            intro t ht
            have h1 : t.1 ∈ chainNames (t₂ :: rest₂) := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
            have h2 : t.2.1 ∈ chainNames (t₂ :: rest₂) := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
            exact ⟨fun h => wN (h ▸ h1),fun h => wN (h ▸ h2)⟩
          have step := ih w (Function.update c w m) (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨wN,ndN⟩) restWords ww
            (fun t ht => by rw [Function.update_of_ne (notW t ht).2]; exact cf t (List.mem_cons_of_mem _ ht))
            (fun t ht => by rw [Function.update_of_ne (notW t ht).1]; exact co t (List.mem_cons_of_mem _ ht))
            (by rw [Function.update_self]; exact vm) (by rw [Function.update_of_ne outW]; exact vOut)
          have cols : ((t₂ :: rest₂).map fun t => ((Function.update c w m) t.1).headD 0) =
              (t₂ :: rest₂).map fun t => (c t.1).headD 0 :=
            List.map_congr_left fun t ht => by rw [Function.update_of_ne (notW t ht).1]
          rw [Function.update_self,Function.update_of_ne outW,cols] at step
          rw [show sumCol T.alphabet.dim word (chainMiddles (t₂ :: rest₂))
              (fun c' => (List.map (vertexTensor T.alphabet ws word c') (stripChain (T.strip s) w (t₂ :: rest₂))).prod)
              (Function.update c w m) = _ from step]
          rfl

/-- **(Section 14) on the drawing** (bent form). The COPY node on `e₀ :: others` with the strip of
`Y` from `e₀` to the leg `e`, reading `y` and writing `y'`, equals the COPY node on
`e :: fs` with the chain of strips from the legs `others` to the new legs `fs`, the `Y`
ribbon threading them in order from `y` to `y'`. The internal ribbons are `e₀` on the left and
`fs` with the middle `Y` ribbons on the right. -/
theorem copyPassage_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (Y : Word)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters) (e₀ e y : ℕ) (ts : List (ℕ × ℕ × ℕ)) (nonempty : ts ≠ [])
    (distinct : (e₀ :: e :: y :: chainNames ts).Nodup)
    (we₀ : word e₀ = [(T.L.strand s,false)]) (we : word e = [(T.L.strand s,false)]) (wy : word y = Y)
    (words : ∀ t ∈ ts, word t.1 = [(T.L.strand s,false)] ∧ word t.2.1 = [(T.L.strand s,false)] ∧ word t.2.2 = Y)
    (c : ℕ → List ℕ) (j : ℕ) (cj : c e = [j]) (hj : j < T.q)
    (cols : ∀ t ∈ ts, ∃ col, c t.1 = [col] ∧ col < T.q)
    (vy : Valid T.alphabet.dim Y (c y)) (vy' : Valid T.alphabet.dim Y (c (chainOut y ts))) :
    regionValue T.alphabet ws word [e₀]
        [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e] c =
      regionValue T.alphabet ws word (ts.map (·.2.1) ++ chainMiddles ts)
        (copyNode T.L (e :: ts.map (·.2.1)) :: stripChain (T.strip s) y ts) c := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
  obtain ⟨⟨e₀e,e₀y,e₀N⟩,⟨ey,eN⟩,yN,ndN⟩ := distinct
  have apart := chain_apart ts ndN
  obtain ⟨tOut,hOut,outEq⟩ := chainOut_out y ts nonempty
  have outN : chainOut y ts ∈ chainNames ts := outEq ▸ (mem_chainNames hOut).2.2
  have colsOnly : ∀ t ∈ ts, ∃ col, c t.1 = [col] := fun t ht => (cols t ht).imp fun _ h => h.1
  have colList := flatMap_singletons c ts colsOnly
  obtain ⟨t₁,rest,rfl⟩ : ∃ t₁ rest, ts = t₁ :: rest := List.exists_cons_of_ne_nil nonempty
  obtain ⟨c₁,hc₁,lt₁⟩ := cols t₁ List.mem_cons_self
  have colsLt : ∀ d ∈ rest.map (fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0), d < T.q := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    obtain ⟨col,hcol,lt⟩ := cols t (List.mem_cons_of_mem _ ht)
    rw [hcol]
    exact lt
  have chainValue := regionValue_stripChain T s ws word Y oldY j (t₁ :: rest) y
  -- the left side
  have lhs : regionValue T.alphabet ws word [e₀]
      [copyNode T.L (e₀ :: (t₁ :: rest).map (·.1)),stripNode (T.strip s) e₀ y (chainOut y (t₁ :: rest)) e] c =
      MagicBlocks.chainBlockR T.old.dim T.q (T.pass s) Y j (c₁ :: rest.map fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0)
        (c y) (c (chainOut y (t₁ :: rest))) := by
    unfold regionValue
    rw [sumCol_cons_single T.alphabet.dim word e₀ (T.L.strand s) we₀]
    simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have others : e₀ ∉ (t₁ :: rest).map (·.1) := fun h => by
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
      exact e₀N (eq ▸ (mem_chainNames ht).1)
    have outE₀ : chainOut y (t₁ :: rest) ≠ e₀ := fun h => e₀N (h ▸ outN)
    calc _ = ∑ i : Fin (T.alphabet.dim (T.L.strand s)),
          (if c₁ = i.val ∧ ∀ d ∈ rest.map (fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0), d = i.val then 1 else 0) *
            MagicBlocks.block T.q (T.pass s) Y j i.val (c y) (c (chainOut y (t₁ :: rest))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [vertexTensor_copyNode T.physical,vertexTensor_strip T ws word _ s e₀ y (chainOut y (t₁ :: rest)) e Y
            i.val j (c y) (c (chainOut y (t₁ :: rest))) we₀ we wy (by rw [outEq]; exact (words tOut hOut).2.2)
            (Function.update_self ..) (by rw [Function.update_of_ne (Ne.symm e₀e)]; exact cj)
            (Function.update_of_ne (Ne.symm e₀y) ..) (Function.update_of_ne outE₀ ..)
            (valid_length vy) (valid_length vy')]
          have h₁ : Function.update c e₀ [i.val] t₁.1 = [c₁] := by
            rw [Function.update_of_ne fun h => others (List.mem_map.mpr ⟨t₁,List.mem_cons_self,h⟩)]
            exact hc₁
          have h₂ : (rest.map fun x => x.1).flatMap (Function.update c e₀ [i.val]) =
              rest.map (fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0) := by
            rw [flatMap_update_away c e₀ [i.val] _ fun h => others (by
              simp only [List.map_cons,List.mem_cons]; exact Or.inr h)]
            exact flatMap_singletons c rest fun t ht => colsOnly t (List.mem_cons_of_mem _ ht)
          simp only [List.flatMap_cons,Function.update_self,h₁,h₂,List.singleton_append,List.cons_append,
            List.nil_append,allEqual_cons_cons]
      _ = ∑ i : Fin T.q,
          (if c₁ = i.val ∧ ∀ d ∈ rest.map (fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0), d = i.val then 1 else 0) *
            MagicBlocks.block T.q (T.pass s) Y j i.val (c y) (c (chainOut y (t₁ :: rest))) :=
          sum_dim_eq T (dim_strand T s) (fun i => (if c₁ = i ∧ ∀ d ∈ rest.map (fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0), d = i
            then 1 else 0) * MagicBlocks.block T.q (T.pass s) Y j i (c y) (c (chainOut y (t₁ :: rest))))
      _ = _ := MagicBlocks.copyPassageR (T.magic s) Y oldY j c₁ _ lt₁ colsLt _ _ (T.valid_old_dim oldY vy)
          (T.valid_old_dim oldY vy')
  rw [lhs]
  -- the right side
  set fs := (t₁ :: rest).map (·.2.1) with fsDef
  have fsNodup : fs.Nodup := chain_outs_nodup _ ndN
  have eFs : e ∉ fs := fun h => by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    exact eN (eq ▸ (mem_chainNames ht).2.1)
  have midsApart : ∀ e' ∈ chainMiddles (t₁ :: rest), e' ∉ (copyNode T.L (e :: fs)).2.map Prod.fst := by
    intro e' he' hp
    rw [ports_copyNode] at hp
    obtain ⟨t,ht,rfl⟩ := chainMiddles_out _ e' he'
    rcases List.mem_cons.mp hp with h | h
    · exact eN (h ▸ (mem_chainNames ht).2.2)
    · obtain ⟨t',ht',eq⟩ := List.mem_map.mp h
      exact (apart t' ht' t ht).2.2 eq
  unfold regionValue
  rw [sumCol_append]
  have inner : ∀ c₁ : ℕ → List ℕ, sumCol T.alphabet.dim word (chainMiddles (t₁ :: rest))
      (fun c' => ((copyNode T.L (e :: fs) :: stripChain (T.strip s) y (t₁ :: rest)).map
        (vertexTensor T.alphabet ws word c')).prod) c₁ =
      vertexTensor T.alphabet ws word c₁ (copyNode T.L (e :: fs)) *
        regionValue T.alphabet ws word (chainMiddles (t₁ :: rest)) (stripChain (T.strip s) y (t₁ :: rest)) c₁ := by
    intro c₁
    simp only [List.map_cons,List.prod_cons]
    exact sumCol_mul_left T.alphabet.dim word _ _ _ (fun c' e' l he' =>
      vertexTensor_update T.alphabet ws word c' _ e' l (midsApart e' he')) c₁
  simp only [inner]
  have hjS : j < T.alphabet.dim (T.L.strand s) := by rw [dim_strand]; exact hj
  rw [sumCol_congr T.alphabet.dim word fs fsNodup _ (fun c₁ => (if AllEqual (j :: fs.flatMap c₁) then 1 else 0) *
      regionValue T.alphabet ws word (chainMiddles (t₁ :: rest)) (stripChain (T.strip s) y (t₁ :: rest)) c₁) c
      fun c₁ _ outside => by
        rw [vertexTensor_copyNode T.physical,List.flatMap_cons,outside e eFs,cj]
        rfl]
  rw [sumCol_copyForce T.alphabet.dim word (T.L.strand s) j hjS _ fs c fsNodup fun f hf => by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact (words t ht).2.1]
  set c'' := fs.foldl (fun c f => Function.update c f [j]) c with c''Def
  have keep : ∀ x ∉ fs, c'' x = c x := fun x hx => by rw [c''Def,foldl_update_apply]; simp [hx]
  have inFs : ∀ x ∈ fs, c'' x = [j] := fun x hx => by rw [c''Def,foldl_update_apply]; simp [hx]
  have yFs : y ∉ fs := fun h => by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    exact yN (eq ▸ (mem_chainNames ht).2.1)
  have outFs : chainOut y (t₁ :: rest) ∉ fs := fun h => by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    exact (apart t ht tOut hOut).2.2 (eq.trans outEq)
  have legsFs : ∀ t ∈ t₁ :: rest, t.1 ∉ fs := fun t ht h => by
    obtain ⟨t',ht',eq⟩ := List.mem_map.mp h
    exact (apart t ht t' ht').1 eq.symm
  rw [chainValue c'' (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨yN,ndN⟩) words wy
    (fun t ht => inFs _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
    (fun t ht => by rw [keep _ (legsFs t ht)]; exact colsOnly t ht)
    (by rw [keep y yFs]; exact vy) (by rw [keep _ outFs]; exact vy')]
  rw [keep y yFs,keep _ outFs]
  have colsEq : ((t₁ :: rest).map fun (t : ℕ × ℕ × ℕ) => (c'' t.1).headD 0) =
      c₁ :: rest.map fun (t : ℕ × ℕ × ℕ) => (c t.1).headD 0 := by
    rw [List.map_cons,keep _ (legsFs t₁ List.mem_cons_self),hc₁]
    congr 1
    exact List.map_congr_left fun t ht => by rw [keep _ (legsFs t (List.mem_cons_of_mem _ ht))]
  rw [colsEq]

end ReplayTable

end SymPlGH.Record.Direct
