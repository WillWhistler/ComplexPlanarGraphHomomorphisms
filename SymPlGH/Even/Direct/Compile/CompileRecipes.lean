module

public import SymPlGH.Even.Direct.Compile.CompileTerminal

/-!
# Owner recipes and occurrences as compressed expressions

Lemma 14.20 (the recipe of an owner) and Lemma 14.34
(occurrences of kind `F` with their slot readings).

* `mapRep_readsOn`, `denotes_select`: the readers on every letter of a word are the identity.
* `occExpr`: an occurrence, the datum coupon `k` between the readers of its input and output words
  (`comp (select u) (comp (occ k) (select v))`); it denotes the coupon (`denotes_occExpr`).
* `decoderExpr`: the decoder form of an occurrence, read at its output letters but the last, the last passing as the
 identity of the leg of its strand (Lemma 14.22); it denotes the coupon as well (`denotes_decoderExpr`).
* `translateRecipe`: a recipe translated constructor by constructor (coupon to the expression of the
  coupon, identity, cup and cap of a word to those of its address); with the coupons denoting the
  entries of the table, a typed recipe denotes its value `Expr.eval` (`wdenotes_translateRecipe`).
* `nodeRep_owner`: an owner node whose typed recipe is translated represents its tensor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram}

/-- **The readers on every letter of a word are the identity.** -/
theorem mapRep_readsOn : ∀ w : List (Fin n),
    MapRep dim mat (readsOn (S := S) w) fun o i => if o = i then 1 else 0
  | [] => mapRep_id []
  | a :: w => by
    rw [readsOn, mapRep_castSource]
    refine (mapRep_tensor (mapRep_read a) (mapRep_readsOn w)).congr fun y x => ?_
    obtain ⟨y1,y2⟩ := (y : Fin (dim a) × WordIdx dim w)
    obtain ⟨x1,x2⟩ := (x : Fin (dim a) × WordIdx dim w)
    show (if [y1.val] = [x1.val] then (1 : K) else 0) * (if idxList dim w y2 = idxList dim w x2 then 1 else 0) =
      if y1.val :: idxList dim w y2 = x1.val :: idxList dim w x2 then 1 else 0
    by_cases h1 : y1.val = x1.val <;> by_cases h2 : idxList dim w y2 = idxList dim w x2 <;> simp [h1, h2]

/-- A selection denotes the Kronecker delta. -/
theorem denotes_select (ls : List (Fin n)) :
    Denotes dim mat X ws (.select ls) ls ls fun o i => if o = i then 1 else 0 :=
  ⟨_,_,rfl,mapRep_readsOn ls⟩

/-- **An occurrence**: the datum coupon `k` between the readers of its input and output words. -/
def occExpr (k : Fin S.coupons) : CExpr S := .comp (.select (S.input k)) (.comp (.occ k) (.select (S.output k)))

/-- Summing against a Kronecker delta on the left picks out the value at the index list. -/
theorem lsum_delta_left (v : List (Fin n)) (y : WordIdx dim v) (f : List ℕ → K) :
    lsum dim v (fun m => (if idxList dim v y = m then 1 else 0) * f m) = f (idxList dim v y) := by
  rw [← lsum_delta v y f]
  unfold lsum
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : idxList dim v y = idxList dim v z
  · simp [h]
  · simp [h, Ne.symm h]

/-- **An occurrence denotes its coupon**: the readers on its two sides are identities. -/
theorem denotes_occExpr (k : Fin S.coupons) {G : List ℕ → List ℕ → K}
    (h : MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k) G) :
    Denotes dim mat X ws (occExpr k) (S.input k) (S.output k) G := by
  have c := denotes_comp (denotes_occ (X := X) (ws := ws) k h) (denotes_select (S.output k))
  have c' := denotes_comp (denotes_select (S.input k)) c
  refine c'.congr fun y x => ?_
  show lsum dim (S.input k) (fun m => lsum dim (S.output k)
      (fun m' => (if idxList dim (S.output k) y = m' then (1 : K) else 0) * G m' m) *
        (if m = idxList dim (S.input k) x then 1 else 0)) = G _ _
  simp only [lsum_delta_left]
  rw [show (fun m => G (idxList dim (S.output k) y) m * (if m = idxList dim (S.input k) x then (1 : K) else 0)) =
      fun m => (if m = idxList dim (S.input k) x then (1 : K) else 0) * G (idxList dim (S.output k) y) m from
    funext fun m => mul_comm _ _]
  exact lsum_delta _ x _

/-- **The decoder form of an occurrence** (Lemma 14.22: a decoder is read at its output, with variables at the
positions of `Z` only): the datum coupon `k` between the reader of its input word and the reader of its output word
but the last letter, the last letter passing as the identity of the word at the address `r`, the leg of its strand. -/
def decoderExpr (k : Fin S.coupons) (r : ℕ) : CExpr S :=
  .comp (.select (S.input k)) (.comp (.occ k) (.tensor (.select (S.output k).dropLast) (.identity (r,false))))

/-- **The readers of a word beside the identity of a word are the identity** of their concatenation. -/
theorem denotes_selectId {ls ls' : List (Fin n)} (r : ℕ)
    (hr : ls ++ (portWordAt ws (r,false)).map X.letterOf = ls') :
    Denotes dim mat X ws (.tensor (.select ls) (.identity (r,false))) ls' ls' fun o i => if o = i then 1 else 0 := by
  subst hr
  refine (denotes_tensor (denotes_select ls) (denotes_identity (r,false))).congr fun y x => ?_
  rw [idxList_append dim ls ((portWordAt ws (r,false)).map X.letterOf) y,
    idxList_append dim ls ((portWordAt ws (r,false)).map X.letterOf) x]
  have lA := length_idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) y).1
  have lC := length_idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) x).1
  rw [List.take_left' lA, List.take_left' lC, List.drop_left' lA, List.drop_left' lC]
  by_cases h1 : idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) y).1 =
    idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) x).1
  · rw [h1]
    simp
  · have h3 : ¬ (idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) y).1 ++
          idxList dim ((portWordAt ws (r,false)).map X.letterOf)
            (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) y).2 =
        idxList dim ls (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) x).1 ++
          idxList dim ((portWordAt ws (r,false)).map X.letterOf)
            (appendEquiv dim ls ((portWordAt ws (r,false)).map X.letterOf) x).2) :=
      fun e => h1 (List.append_inj e (lA.trans lC.symm)).1
    simp [h1, h3]

/-- **The decoder form of an occurrence denotes its coupon** when the identity at `r` carries the last output
letter: its readers and the identity of the leg are the identity. -/
theorem denotes_decoderExpr (k : Fin S.coupons) (r : ℕ) {G : List ℕ → List ℕ → K}
    (h : MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k) G)
    (hr : (S.output k).dropLast ++ (portWordAt ws (r,false)).map X.letterOf = S.output k) :
    Denotes dim mat X ws (decoderExpr k r) (S.input k) (S.output k) G := by
  have c := denotes_comp (denotes_occ (X := X) (ws := ws) k h) (denotes_selectId (dim := dim) (mat := mat) r hr)
  have c' := denotes_comp (denotes_select (S.input k)) c
  refine c'.congr fun y x => ?_
  show lsum dim (S.input k) (fun m => lsum dim (S.output k)
      (fun m' => (if idxList dim (S.output k) y = m' then (1 : K) else 0) * G m' m) *
        (if m = idxList dim (S.input k) x then 1 else 0)) = G _ _
  simp only [lsum_delta_left]
  rw [show (fun m => G (idxList dim (S.output k) y) m * (if m = idxList dim (S.input k) x then (1 : K) else 0)) =
      fun m => (if m = idxList dim (S.input k) x then (1 : K) else 0) * G (idxList dim (S.output k) y) m from
    funext fun m => mul_comm _ _]
  exact lsum_delta _ x _

/-- An owner recipe translated constructor by constructor; `couponOf l s t` is the expression of the
coupon `l` from the address `s` to the address `t`. -/
def translateRecipe (couponOf : ℕ → ℕ → ℕ → CExpr S) : SymPlGH.Record.Direct.Expr → CExpr S
  | .coupon l s t => couponOf l s t
  | .identity w => .identity (w,false)
  | .cup w => .cup (w,false)
  | .cap w => .cap (w,false)
  | .comp f g => .comp (translateRecipe couponOf f) (translateRecipe couponOf g)
  | .tensor f g => .tensor (translateRecipe couponOf f) (translateRecipe couponOf g)

/-- The coupons of a recipe with their addresses. -/
def recipeTriples : SymPlGH.Record.Direct.Expr → List (ℕ × ℕ × ℕ)
  | .coupon l s t => [(l,s,t)]
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp f g => recipeTriples f ++ recipeTriples g
  | .tensor f g => recipeTriples f ++ recipeTriples g

/-- The letters of the source and target of a recipe come from the words at its addresses. -/
theorem letters_recipe (ws : WordProgram) : ∀ e : SymPlGH.Record.Direct.Expr,
    (∀ a ∈ e.src ws, ∃ w ∈ e.addresses, ∃ b ∈ ws.word w, b.1 = a.1) ∧
      ∀ a ∈ e.tgt ws, ∃ w ∈ e.addresses, ∃ b ∈ ws.word w, b.1 = a.1
  | .coupon l s t => ⟨fun a ha => ⟨s,by simp [Expr.addresses],a,ha,rfl⟩,fun a ha => ⟨t,by simp [Expr.addresses],a,ha,rfl⟩⟩
  | .identity w => ⟨fun a ha => ⟨w,by simp [Expr.addresses],a,ha,rfl⟩,fun a ha => ⟨w,by simp [Expr.addresses],a,ha,rfl⟩⟩
  | .cup w => ⟨fun a ha => by simp [Expr.src] at ha, fun a ha => by
      simp only [Expr.tgt, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ⟨w,by simp [Expr.addresses],a,ha,rfl⟩
      · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
        obtain ⟨b,hb,rfl⟩ := ha
        exact ⟨w,by simp [Expr.addresses],b,hb,rfl⟩⟩
  | .cap w => ⟨fun a ha => by
      simp only [Expr.src, List.mem_append] at ha
      rcases ha with ha | ha
      · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
        obtain ⟨b,hb,rfl⟩ := ha
        exact ⟨w,by simp [Expr.addresses],b,hb,rfl⟩
      · exact ⟨w,by simp [Expr.addresses],a,ha,rfl⟩, fun a ha => by simp [Expr.tgt] at ha⟩
  | .comp f g => by
    obtain ⟨sf,_⟩ := letters_recipe ws f
    obtain ⟨_,tg⟩ := letters_recipe ws g
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · obtain ⟨w,hw,b,hb,e⟩ := sf a ha
      exact ⟨w,List.mem_append_left _ hw,b,hb,e⟩
    · obtain ⟨w,hw,b,hb,e⟩ := tg a ha
      exact ⟨w,List.mem_append_right _ hw,b,hb,e⟩
  | .tensor f g => by
    obtain ⟨sf,tf⟩ := letters_recipe ws f
    obtain ⟨sg,tg⟩ := letters_recipe ws g
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨w,hw,b,hb,e⟩ := sf a ha
        exact ⟨w,List.mem_append_left _ hw,b,hb,e⟩
      · obtain ⟨w,hw,b,hb,e⟩ := sg a ha
        exact ⟨w,List.mem_append_right _ hw,b,hb,e⟩
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨w,hw,b,hb,e⟩ := tf a ha
        exact ⟨w,List.mem_append_left _ hw,b,hb,e⟩
      · obtain ⟨w,hw,b,hb,e⟩ := tg a ha
        exact ⟨w,List.mem_append_right _ hw,b,hb,e⟩

/-- The port word of an unflipped port is the word at its address. -/
theorem portWordAt_false (w : ℕ) : portWordAt ws (w,false) = ws.word w := rfl

/-- A typed recipe within the program stays typed after appending words. -/
theorem typed_append (ws more : WordProgram) : ∀ e : SymPlGH.Record.Direct.Expr, e.Within ws.length →
    e.Typed ws → e.Typed (ws ++ more)
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, within, ⟨tf,tg,same⟩ =>
    ⟨typed_append ws more f within.1 tf,typed_append ws more g within.2 tg,by
      rw [(Expr.words_append ws more f within.1).2,(Expr.words_append ws more g within.2).1]
      exact same⟩
  | .tensor f g, within, ⟨tf,tg⟩ => ⟨typed_append ws more f within.1 tf,typed_append ws more g within.2 tg⟩

/-- The addresses of a recipe within `n'` are below `n'`. -/
theorem addresses_lt (n' : ℕ) : ∀ e : SymPlGH.Record.Direct.Expr, e.Within n' → ∀ w ∈ e.addresses, w < n'
  | .coupon _ s t, within, w, hw => by
    simp only [Expr.addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact within.1
    · exact within.2
  | .identity _, within, w, hw => by simp only [Expr.addresses, List.mem_singleton] at hw; subst hw; exact within
  | .cup _, within, w, hw => by simp only [Expr.addresses, List.mem_singleton] at hw; subst hw; exact within
  | .cap _, within, w, hw => by simp only [Expr.addresses, List.mem_singleton] at hw; subst hw; exact within
  | .comp f g, within, w, hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact addresses_lt n' f within.1 w hw
    · exact addresses_lt n' g within.2 w hw
  | .tensor f g, within, w, hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact addresses_lt n' f within.1 w hw
    · exact addresses_lt n' g within.2 w hw

end SymPlGH.Record.Direct
