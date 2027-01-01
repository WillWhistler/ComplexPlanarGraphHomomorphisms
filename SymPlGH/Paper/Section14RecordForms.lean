module

public import SymPlGH.Paper.Section14RecordInterface
public import SymPlGH.Paper.WireSystemRouteBoxClosures
public import SymPlGH.Paper.WireSystemBentMaps
public import SymPlGH.Even.Direct.White.WhitePetalNaturalMaps

/-!
# The base-vector forms of the boxes of a record: the three rules

The proof of Lemma 14.23 (paragraph `Boxes`) stores with every node of an expression its base-vector form
`J(β_{N'} ⊗ β_N)` (Lemma 14.34(a)): a map `J` of the system, commuting with the passages of both colours, applied to
the base vectors. The forms of the three operations on boxes are obtained from the forms of their parts:

* **closing**: the pairing of a string with its dual commutes with the passages, so `J` is followed by the pairing
  (`FormOf.close`);
* **juxtaposition**: `(J₁ ⊗ J₂)` composed with a map of the system that sends the base vectors of the product
  currents to the four base vectors of the parts (`FormOf.juxt`; the map is `(1 ⊗ π⁻¹ ⊗ 1)(R* ⊗ R*)`);
* **placing a cup** of a string `Y` at a letter of the string: `J` followed by the insertion of the cup, which
  commutes with the passages (`FormOf.placeCup`);
* **rotation** from `Y Y'` to `Y' Y`: the snake of `Y` with a map of the system that carries the base vectors across
  `Y^∨` (`FormOf.rotate`; the map is made of the two transports `π`).

The statements are on values (`NVal`): a vector `v` has the form `(base, J)` when `v` is `J` applied to `base` at
every valid index list of its string, and `J` commutes with the passages of both colours of an open kit.

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.WireSystemRoute (isNaturalMap_close valid_close isNaturalMap_bendLast isNaturalMap_const_mul)
open scoped BigOperators

/-! ## Forms of values -/

/-- **A base-vector form of a vector**: at every valid index list of its string the vector `v` is the map `J`
applied to the vector `base` (the base vectors of the form), and `J` commutes with the passages of both colours of
the open kit `Kt`. The entries are summed over the dimensions `dim`. -/
def FormOf (dim : ℕ → ℕ) (Kt : OpenKit) (v base J : NVal) : Prop :=
  (∀ o, Valid dim v.tgt o → v.f o [] = (NVal.comp dim base J).f o []) ∧
    ∀ s : Bool, IsNaturalMap Kt.dim Kt.q (Kt.pass s) J.src J.tgt J.f

/-- **The laws of the passages** of an open kit on a list of letters: for each colour a magic array whose dual
letters carry the mates. -/
structure PassLaws (Kt : OpenKit) (letters : List ℕ) : Prop where
  magic : ∀ s, MagicBlocks Kt.dim letters Kt.q (Kt.pass s)
  mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a

/-! ## Sums -/

theorem sumOver_zero' (dim : ℕ → ℕ) (W : Word) : sumOver dim W (fun _ => (0 : ℂ)) = 0 := by
  rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 0 by simp, sumOver_mul_left]
  simp

theorem length_dualWord' (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

/-! ## Closing -/

/-- **The form of a closed vector** (proof of Lemma 14.23, `Boxes`, closing): the pairing of a string `Y` with its
dual `Y^∨` commutes with the passages, so closing `Y Y^∨` in the string `Y₁ Y Y^∨ Y₂` of a vector with the form
`(base, J)` gives a vector with the form `(base, J')`, `J'` the map `J` followed by the pairing. -/
theorem FormOf.close {dim : ℕ → ℕ} {Kt : OpenKit} {letters : List ℕ} (hdim : dim = Kt.dim)
    (PL : PassLaws Kt letters) {v base J : NVal} (h : FormOf dim Kt v base J) {Y₁ Y Y₂ : Word}
    (hY : MagicBlocks.OnWord letters Y) (hv : v.tgt = Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂))
    (hJ : J.tgt = v.tgt) :
    FormOf dim Kt (NVal.closeOut dim Y₁.length Y.length v) base (NVal.closeOut dim Y₁.length Y.length J) := by
  have hm : (v.tgt.drop Y₁.length).take Y.length = Y := by
    rw [hv, List.drop_left, List.append_assoc, List.take_left]
  have ht : v.tgt.take Y₁.length ++ v.tgt.drop (Y₁.length + 2 * Y.length) = Y₁ ++ Y₂ := by
    rw [hv, List.take_left]
    congr 1
    rw [show Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) = (Y₁ ++ (Y ++ WordNode.dualWord Y)) ++ Y₂ by simp,
      List.drop_left' (by simp [length_dualWord']; omega)]
  constructor
  · intro o vo
    have vo' : Valid dim (Y₁ ++ Y₂) o := by
      have : (NVal.closeOut dim Y₁.length Y.length v).tgt = Y₁ ++ Y₂ := ht
      rw [this] at vo; exact vo
    simp only [NVal.closeOut, NVal.comp]
    rw [hm, show (J.tgt.drop Y₁.length).take Y.length = Y by rw [hJ, hm]]
    have e : ∀ u, Valid dim Y u → v.f (o.take Y₁.length ++ u ++ u.reverse ++ o.drop Y₁.length) [] =
        (NVal.comp dim base J).f (o.take Y₁.length ++ u ++ u.reverse ++ o.drop Y₁.length) [] := by
      intro u vu
      refine h.1 _ ?_
      rw [hv]
      have := valid_close (Y₁ := Y₁) (Y₂ := Y₂) vo' vu
      simpa only [List.append_assoc] using this
    rw [sumOver_congr dim Y e]
    simp only [NVal.comp]
    by_cases hc : base.tgt = J.src
    · simp only [hc, ↓reduceIte]
      rw [sumOver_comm]
      refine sumOver_congr dim _ fun m _ => ?_
      rw [sumOver_mul_right]
    · simp only [hc, ↓reduceIte]
      exact sumOver_zero' dim Y
  · intro s
    have n := h.2 s
    rw [hJ, hv] at n
    have c := isNaturalMap_close (PL.magic s) (PL.mate s) J.src Y₁ Y Y₂ hY J.f n
    have tJ : (NVal.closeOut dim Y₁.length Y.length J).tgt = Y₁ ++ Y₂ := by
      show J.tgt.take Y₁.length ++ J.tgt.drop (Y₁.length + 2 * Y.length) = Y₁ ++ Y₂
      rw [hJ]; exact ht
    rw [tJ]
    refine IsNaturalMap.congr_valid (fun o i _ _ => ?_) c
    show _ = sumOver dim ((J.tgt.drop Y₁.length).take Y.length)
      (fun u => J.f (o.take Y₁.length ++ u ++ u.reverse ++ o.drop Y₁.length) i)
    rw [show (J.tgt.drop Y₁.length).take Y.length = Y by rw [hJ, hm], hdim]
    simp only [List.append_assoc]

/-! ## Juxtaposition -/

theorem valid_append_split {dim : ℕ → ℕ} {U V : Word} {m : List ℕ} (vm : Valid dim (U ++ V) m) :
    Valid dim U (m.take U.length) ∧ Valid dim V (m.drop U.length) := ⟨vm.take_append, vm.drop_append⟩

/-- **The form of a juxtaposition** (proof of Lemma 14.23, `Boxes`, juxtaposition): for vectors with the forms
`(β₁, J₁)` and `(β₂, J₂)` and a map `G` of the system from the string of a vector `β` to the strings of `β₁ β₂`, which
sends `β` to `β₁ ⊗ β₂` (`gather`), the tensor product of the two vectors has the form `(β, (J₁ ⊗ J₂) G)`. -/
theorem FormOf.juxt {dim : ℕ → ℕ} {Kt : OpenKit} (hdim : dim = Kt.dim) {v₁ v₂ b₁ b₂ J₁ J₂ base G : NVal}
    (h₁ : FormOf dim Kt v₁ b₁ J₁) (h₂ : FormOf dim Kt v₂ b₂ J₂) (hb₁ : b₁.tgt = J₁.src) (hb₂ : b₂.tgt = J₂.src)
    (hv₁ : v₁.tgt = J₁.tgt) (hv₂ : v₂.tgt = J₂.tgt) (hG : G.tgt = J₁.src ++ J₂.src) (hbase : base.tgt = G.src)
    (gather : ∀ m, Valid dim G.tgt m →
      sumOver dim G.src (fun u => G.f m u * base.f u []) = b₁.f (m.take J₁.src.length) [] * b₂.f (m.drop J₁.src.length) [])
    (natG : ∀ s, IsNaturalMap Kt.dim Kt.q (Kt.pass s) G.src G.tgt G.f) :
    FormOf dim Kt (v₁.tensor v₂) base (NVal.comp dim G (J₁.tensor J₂)) := by
  subst hdim
  constructor
  · intro o vo
    have vo₁ : Valid Kt.dim v₁.tgt (o.take v₁.tgt.length) := vo.take_append
    have vo₂ : Valid Kt.dim v₂.tgt (o.drop v₁.tgt.length) := vo.drop_append
    show v₁.f (o.take v₁.tgt.length) ([].take v₁.src.length) * v₂.f (o.drop v₁.tgt.length) ([].drop v₁.src.length) = _
    simp only [List.take_nil, List.drop_nil]
    rw [h₁.1 _ vo₁, h₂.1 _ vo₂]
    simp only [NVal.comp, NVal.tensor, hb₁, hb₂, hG, hbase, ↓reduceIte, hv₁]
    symm
    calc _ = sumOver Kt.dim G.src (fun u => sumOver Kt.dim (J₁.src ++ J₂.src) (fun m =>
          J₁.f (o.take J₁.tgt.length) (m.take J₁.src.length) * J₂.f (o.drop J₁.tgt.length) (m.drop J₁.src.length) *
            G.f m u * base.f u [])) := sumOver_congr _ _ fun u _ => (sumOver_mul_right _ _ _).symm
      _ = sumOver Kt.dim (J₁.src ++ J₂.src) (fun m => sumOver Kt.dim G.src (fun u =>
          J₁.f (o.take J₁.tgt.length) (m.take J₁.src.length) * J₂.f (o.drop J₁.tgt.length) (m.drop J₁.src.length) *
            G.f m u * base.f u [])) := by rw [sumOver_comm]
      _ = sumOver Kt.dim (J₁.src ++ J₂.src) (fun m =>
          J₁.f (o.take J₁.tgt.length) (m.take J₁.src.length) * J₂.f (o.drop J₁.tgt.length) (m.drop J₁.src.length) *
            (b₁.f (m.take J₁.src.length) [] * b₂.f (m.drop J₁.src.length) [])) := by
          refine sumOver_congr _ _ fun m vm => ?_
          rw [← gather m (by rw [hG]; exact vm), ← sumOver_mul_left]
          exact sumOver_congr _ _ fun u _ => by ring
      _ = _ := by
          rw [sumOver_append_words, ← sumOver_mul_right]
          refine sumOver_congr _ _ fun m₁ vm₁ => ?_
          rw [← sumOver_mul_left]
          refine sumOver_congr _ _ fun m₂ _ => ?_
          have l₁ : m₁.length = J₁.src.length := valid_length vm₁
          simp only [List.take_left' l₁, List.drop_left' l₁]
          ring
  · intro s
    have t := isNaturalMap_tensor (h₁.2 s) (h₂.2 s)
    rw [← hG] at t
    have c := isNaturalMap_comp (natG s) t
    refine IsNaturalMap.congr_valid (fun o i _ _ => ?_) c
    simp only [NVal.comp, NVal.tensor]
    exact (ite_cond_eq_true _ _ (eq_true hG)).symm

/-! ## Rotation -/

/-- **The snake of a string** of the rotation of a form from `P R` to `R P`: for maps `J : UB → P R` and
`G : U' Q → Q UB`, `Q = P^∨`, the map `U' → R P` reading `Σ_(z, u) G(z u, u' p^r) J(z^r r, u)`. -/
def snakeVal (dim : ℕ → ℕ) (U' Q R : Word) (G J : NVal) : NVal :=
  ⟨U', R ++ WordNode.dualWord Q, fun o b' => sumOver dim Q (fun z => sumOver dim J.src (fun u =>
    G.f (z ++ u) (b' ++ (o.drop R.length).reverse) * J.f (z.reverse ++ o.take R.length) u))⟩

/-- **A map carries the base vectors across a string** (Lemma 14.13(a), the two maps `π` of the paragraph
`Boxes`): `G : U' Q → Q UB` sends `β' ⊗ e_x` to `e_x ⊗ β` for every index list `x` of `Q`. -/
def CarriesBase (dim : ℕ → ℕ) (Q : Word) (G base' base : NVal) : Prop :=
  ∀ z x u, Valid dim Q z → Valid dim Q x → Valid dim G.tgt (z ++ u) →
    sumOver dim base'.tgt (fun u' => G.f (z ++ u) (u' ++ x) * base'.f u' []) =
      (if z = x then 1 else 0) * base.f u []

/-- **The form of a rotation** (proof of Lemma 14.23, `Boxes`, rotation): for a vector on `P R` with the form
`(β, J)` and a map `G : U' P^∨ → P^∨ UB` of the system carrying `β'` on `U'` across `P^∨` to `β`, the vector read on
`R P` has the form `(β', snake)`, the snake of `P` with `G`. -/
theorem FormOf.rotate {dim : ℕ → ℕ} {Kt : OpenKit} {letters : List ℕ} (hdim : dim = Kt.dim)
    (PL : PassLaws Kt letters) {v base base' J G : NVal} {P R U' : Word} (h : FormOf dim Kt v base J)
    (hP : MagicBlocks.OnWord letters P) (hv : v.tgt = P ++ R) (hJ : J.tgt = P ++ R) (hb : base.tgt = J.src)
    (hG : G.src = U' ++ WordNode.dualWord P) (hGt : G.tgt = WordNode.dualWord P ++ J.src)
    (hb' : base'.tgt = U')
    (carry : CarriesBase dim (WordNode.dualWord P) G base' base)
    (natG : ∀ s, IsNaturalMap Kt.dim Kt.q (Kt.pass s) G.src G.tgt G.f) :
    FormOf dim Kt (NVal.rotateOut P.length v) base' (snakeVal dim U' (WordNode.dualWord P) R G J) := by
  subst hdim
  set Q := WordNode.dualWord P with hQ
  have hdQ : WordNode.dualWord Q = P := dualWord_dualWord P
  have hQl : Q.length = P.length := length_dualWord' P
  have hQ' : MagicBlocks.OnWord letters Q := by
    intro x hx
    simp only [hQ, WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hP y hy
  constructor
  · intro o vo
    have tl : (NVal.rotateOut P.length v).tgt = R ++ P := by
      show v.tgt.drop P.length ++ v.tgt.take P.length = R ++ P
      rw [hv, List.drop_left, List.take_left]
    rw [tl] at vo
    have vR : Valid Kt.dim R (o.take R.length) := vo.take_append
    have vP : Valid Kt.dim P (o.drop R.length) := vo.drop_append
    have len : v.tgt.length - P.length = R.length := by rw [hv]; simp
    show v.f (o.drop (v.tgt.length - P.length) ++ o.take (v.tgt.length - P.length)) [] = _
    rw [len, h.1 _ (by rw [hv]; exact List.rel_append vP vR)]
    simp only [NVal.comp, snakeVal, hb, hb', ↓reduceIte]
    have vx : Valid Kt.dim Q (o.drop R.length).reverse := valid_dualWord_reverse vP
    calc sumOver Kt.dim J.src (fun m => J.f (o.drop R.length ++ o.take R.length) m * base.f m [])
        = sumOver Kt.dim Q (fun z => sumOver Kt.dim J.src (fun u =>
            (if z = (o.drop R.length).reverse then 1 else 0) * base.f u [] *
              J.f (z.reverse ++ o.take R.length) u)) := by
          rw [sumOver_comm]
          refine sumOver_congr _ _ fun u _ => ?_
          rw [sumOver_congr _ _ (fun z _ => show (if z = (o.drop R.length).reverse then (1 : ℂ) else 0) *
              base.f u [] * J.f (z.reverse ++ o.take R.length) u = (if (o.drop R.length).reverse = z then 1 else 0) *
              (base.f u [] * J.f (z.reverse ++ o.take R.length) u) by
                by_cases hz : z = (o.drop R.length).reverse
                · subst hz; simp
                · have hz' : ¬ (o.drop R.length).reverse = z := fun e => hz e.symm
                  simp [hz, hz']),
            MagicBlocks.sumOver_delta Kt.dim Q _ vx, List.reverse_reverse, mul_comm]
      _ = sumOver Kt.dim Q (fun z => sumOver Kt.dim J.src (fun u =>
            sumOver Kt.dim U' (fun u' => G.f (z ++ u) (u' ++ (o.drop R.length).reverse) * base'.f u' []) *
              J.f (z.reverse ++ o.take R.length) u)) := by
          refine sumOver_congr _ _ fun z vz => sumOver_congr _ _ fun u vu => ?_
          rw [← hb', carry z _ u vz vx (by rw [hGt]; exact List.rel_append vz vu)]
      _ = _ := by
          rw [← hb']
          simp only [← sumOver_mul_right]
          symm
          rw [sumOver_comm]
          refine sumOver_congr _ _ fun z _ => ?_
          rw [sumOver_comm]
          refine sumOver_congr _ _ fun u _ => ?_
          refine sumOver_congr _ _ fun u' _ => ?_
          ring
  · intro s
    have M := PL.magic s
    have mate := PL.mate s
    -- the identity on `Q` beside `J`
    have t := isNaturalMap_tensor (isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s) Q) (h.2 s)
    rw [hJ, show P ++ R = WordNode.dualWord Q ++ R by rw [hdQ]] at t
    have t' : IsNaturalMap Kt.dim Kt.q (Kt.pass s) (Q ++ J.src) ([] ++ ((Q ++ WordNode.dualWord Q) ++ R))
        (fun o i => (if o.take Q.length = i.take Q.length then (1 : ℂ) else 0) *
          J.f (o.drop Q.length) (i.drop Q.length)) := by
      simpa only [List.nil_append, List.append_assoc] using t
    have c := isNaturalMap_close M mate (Q ++ J.src) [] Q R hQ' _ t'
    -- the string `P` bent from the output to the input
    have jq : IsNaturalMap Kt.dim Kt.q (Kt.pass s) (Q ++ J.src) R
        (fun o i => J.f ((i.take Q.length).reverse ++ o) (i.drop Q.length)) := by
      refine IsNaturalMap.congr_valid (fun o i _ vi => ?_) c
      simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero]
      have vz : Valid Kt.dim Q (i.take Q.length) := vi.take_append
      rw [← MagicBlocks.sumOver_delta Kt.dim Q _ vz (fun x => J.f (x.reverse ++ o) (i.drop Q.length))]
      refine sumOver_congr _ _ fun x vx => ?_
      have lx : x.length = Q.length := valid_length vx
      rw [List.append_assoc, List.take_left' lx, List.drop_left' lx]
      by_cases hx : i.take Q.length = x
      · subst hx; simp
      · have hx' : ¬ x = i.take Q.length := fun e => hx e.symm
        simp [hx, hx']
    rw [← hGt] at jq
    have cG := isNaturalMap_comp (natG s) jq
    rw [hG] at cG
    have bl := isNaturalMap_bendLast M mate U' Q R hQ' _ cG
    refine IsNaturalMap.congr_valid (fun o b' _ _ => ?_) bl
    show sumOver Kt.dim G.tgt _ = sumOver Kt.dim Q _
    rw [hGt, sumOver_append_words]
    refine sumOver_congr _ _ fun z vz => sumOver_congr _ _ fun u _ => ?_
    have lz : z.length = Q.length := valid_length vz
    simp only [List.take_left' lz, List.drop_left' lz]
    ring

/-! ## Placing a cup -/

/-- **The form of a vector with a placed cup** (proof of Lemma 14.23, `Boxes`): the cup of a string `Y` commutes with
the passages, so placing it at the letter `|Y₁|` of the string `Y₁ Y₂` of a vector with the form `(base, J)` gives a
vector with the form `(base, J')`, `J'` the map `J` followed by the placing of the cup. -/
theorem FormOf.placeCup {dim : ℕ → ℕ} {Kt : OpenKit} {letters : List ℕ} (hdim : dim = Kt.dim)
    (PL : PassLaws Kt letters) {v base J : NVal} (h : FormOf dim Kt v base J) {Y₁ Y Y₂ : Word}
    (hY : MagicBlocks.OnWord letters Y) (hv : v.tgt = Y₁ ++ Y₂) (hJ : J.tgt = v.tgt) :
    FormOf dim Kt (NVal.insertOut Y₁.length (NVal.cupOf Y) v) base
      (NVal.insertOut Y₁.length (NVal.cupOf Y) J) := by
  subst hdim
  have hc : (NVal.cupOf Y).tgt = Y ++ WordNode.dualWord Y := rfl
  have tv : ∀ x : NVal, x.tgt = Y₁ ++ Y₂ →
      (NVal.insertOut Y₁.length (NVal.cupOf Y) x).tgt = Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) := by
    intro x hx
    show x.tgt.take Y₁.length ++ (NVal.cupOf Y).tgt ++ x.tgt.drop Y₁.length = _
    rw [hx, List.take_left, List.drop_left, hc, List.append_assoc]
  have drop2 : ∀ o, Valid Kt.dim (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) o →
      Valid Kt.dim Y₂ (o.drop (Y₁.length + (NVal.cupOf Y).tgt.length)) := by
    intro o vo
    have := vo.drop_append.drop_append
    rw [List.drop_drop] at this
    rw [hc]; exact this
  have split : ∀ o, Valid Kt.dim (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) o →
      Valid Kt.dim (Y₁ ++ Y₂) (o.take Y₁.length ++ o.drop (Y₁.length + (NVal.cupOf Y).tgt.length)) :=
    fun o vo => List.rel_append vo.take_append (drop2 o vo)
  constructor
  · intro o vo
    rw [tv v hv] at vo
    show (NVal.cupOf Y).f ((o.drop Y₁.length).take (NVal.cupOf Y).tgt.length) [] *
        v.f (o.take Y₁.length ++ o.drop (Y₁.length + (NVal.cupOf Y).tgt.length)) [] = _
    rw [h.1 _ (by rw [hv]; exact split o vo)]
    simp only [NVal.comp, NVal.insertOut]
    by_cases hb : base.tgt = J.src
    · simp only [hb, ↓reduceIte]
      rw [← sumOver_mul_left]
      exact sumOver_congr _ _ fun m _ => by ring
    · simp only [hb, ↓reduceIte, mul_zero]
  · intro s
    have M := PL.magic s
    have cupN : IsNaturalMap Kt.dim Kt.q (Kt.pass s) [] (Y ++ WordNode.dualWord Y) (NVal.cupOf Y).f :=
      isNaturalMap_ofState (by
        refine (isNaturalState_cup M Y hY fun x hx => PL.mate s x (hY x hx)).congr_valid ?_
        intro l _
        simp [NVal.cupOf])
    have T := isNaturalMap_tensor (isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s) Y₁)
      (isNaturalMap_tensor cupN (isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s) Y₂))
    simp only [List.nil_append] at T
    have n := h.2 s
    rw [hJ, hv] at n
    have c := isNaturalMap_comp n T
    rw [show (NVal.insertOut Y₁.length (NVal.cupOf Y) J).tgt = Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) from
      tv J (hJ.trans hv)]
    refine IsNaturalMap.congr_valid (fun o b vo _ => ?_) c
    show _ = (NVal.cupOf Y).f ((o.drop Y₁.length).take (NVal.cupOf Y).tgt.length) [] *
        J.f (o.take Y₁.length ++ o.drop (Y₁.length + (NVal.cupOf Y).tgt.length)) b
    have v₂ := drop2 o vo
    have v₁ : Valid Kt.dim Y₁ (o.take Y₁.length) := vo.take_append
    rw [sumOver_append_words]
    refine (sumOver_congr _ _ fun m₁ vm₁ => ?_).trans (MagicBlocks.sumOver_delta Kt.dim Y₁ _ v₁ (fun m₁ =>
      (NVal.cupOf Y).f ((o.drop Y₁.length).take (NVal.cupOf Y).tgt.length) [] *
        J.f (m₁ ++ o.drop (Y₁.length + (NVal.cupOf Y).tgt.length)) b))
    have l₁ : m₁.length = Y₁.length := valid_length vm₁
    refine (sumOver_congr _ _ fun m₂ _ => ?_).trans (MagicBlocks.sumOver_delta Kt.dim Y₂ _ v₂ (fun m₂ =>
      (if o.take Y₁.length = m₁ then (1 : ℂ) else 0) *
        ((NVal.cupOf Y).f ((o.drop Y₁.length).take (NVal.cupOf Y).tgt.length) [] * J.f (m₁ ++ m₂) b)))
    simp only [List.take_left' l₁, List.drop_left' l₁, List.length_nil, List.take_zero, List.drop_zero,
      List.drop_drop, hc]
    ring

/-! ## Maps agreeing on the valid index lists, and constants -/

/-- **A form reads its map only at valid index lists**: a map with the same strings and the same entries there gives
the same form. -/
theorem FormOf.congr_map {dim : ℕ → ℕ} {Kt : OpenKit} (hdim : dim = Kt.dim) {v base J J' : NVal}
    (h : FormOf dim Kt v base J) (hv : v.tgt = J.tgt) (hs : J'.src = J.src) (ht : J'.tgt = J.tgt)
    (e : ∀ o i, Valid dim J.tgt o → Valid dim J.src i → J'.f o i = J.f o i) : FormOf dim Kt v base J' := by
  subst hdim
  refine ⟨fun o vo => ?_, fun s => ?_⟩
  · rw [h.1 o vo]
    simp only [NVal.comp, hs, ht]
    by_cases hb : base.tgt = J.src
    · simp only [hb, ↓reduceIte]
      refine sumOver_congr _ _ fun m vm => ?_
      rw [e o m (by rw [← hv]; exact vo) vm]
    · simp only [hb, ↓reduceIte]
  · rw [hs, ht]
    exact (h.2 s).congr_valid fun o i vo vi => (e o i vo vi).symm

/-- **The form of a juxtaposition, with a constant** (proof of Lemma 14.23, `Boxes`): as `FormOf.juxt`, for a map
`G` that sends `β` to `c (β₁ ⊗ β₂)` with `c ≠ 0`; the map of the form is `c⁻¹ (J₁ ⊗ J₂) G`. -/
theorem FormOf.juxt_const {dim : ℕ → ℕ} {Kt : OpenKit} (hdim : dim = Kt.dim) {v₁ v₂ b₁ b₂ J₁ J₂ base G : NVal}
    (h₁ : FormOf dim Kt v₁ b₁ J₁) (h₂ : FormOf dim Kt v₂ b₂ J₂) (hb₁ : b₁.tgt = J₁.src) (hb₂ : b₂.tgt = J₂.src)
    (hv₁ : v₁.tgt = J₁.tgt) (hv₂ : v₂.tgt = J₂.tgt) (hG : G.tgt = J₁.src ++ J₂.src) (hbase : base.tgt = G.src)
    {c : ℂ} (hc : c ≠ 0)
    (gather : ∀ m, Valid dim G.tgt m → sumOver dim G.src (fun u => G.f m u * base.f u []) =
      c * (b₁.f (m.take J₁.src.length) [] * b₂.f (m.drop J₁.src.length) []))
    (natG : ∀ s, IsNaturalMap Kt.dim Kt.q (Kt.pass s) G.src G.tgt G.f) :
    FormOf dim Kt (v₁.tensor v₂) base (NVal.smul c⁻¹ (NVal.comp dim G (J₁.tensor J₂))) := by
  have f := FormOf.juxt hdim h₁ h₂ hb₁ hb₂ hv₁ hv₂ (G := NVal.smul c⁻¹ G) hG hbase (fun m vm => by
      show sumOver dim G.src (fun u => c⁻¹ * G.f m u * base.f u []) = _
      rw [sumOver_congr _ _ fun u _ => mul_assoc _ _ _, sumOver_mul_left, gather m vm, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul])
    (fun s => isNaturalMap_const_mul c⁻¹ (natG s))
  refine f.congr_map hdim (by show v₁.tgt ++ v₂.tgt = J₁.tgt ++ J₂.tgt; rw [hv₁, hv₂]) rfl rfl fun o i _ _ => ?_
  simp only [NVal.smul, NVal.comp]
  have hG' : G.tgt = (J₁.tensor J₂).src := hG
  rw [ite_cond_eq_true _ _ (eq_true hG')]
  first
    | rw [if_pos (show (NVal.smul c⁻¹ G).tgt = (J₁.tensor J₂).src from hG')]
    | simp only [hG', ↓reduceIte]
  rw [← sumOver_mul_left]
  exact sumOver_congr _ _ fun m _ => by ring

/-- **The form of a rotation, with a constant** (proof of Lemma 14.23, `Boxes`): as `FormOf.rotate`, for a map `G`
that carries `β'` across `P^∨` to `c β` with `c ≠ 0`; the map of the form is `c⁻¹` times the snake. -/
theorem FormOf.rotate_const {dim : ℕ → ℕ} {Kt : OpenKit} {letters : List ℕ} (hdim : dim = Kt.dim)
    (PL : PassLaws Kt letters) {v base base' J G : NVal} {P R U' : Word} (h : FormOf dim Kt v base J)
    (hP : MagicBlocks.OnWord letters P) (hv : v.tgt = P ++ R) (hJ : J.tgt = P ++ R) (hb : base.tgt = J.src)
    (hG : G.src = U' ++ WordNode.dualWord P) (hGt : G.tgt = WordNode.dualWord P ++ J.src)
    (hb' : base'.tgt = U') {c : ℂ} (hc : c ≠ 0)
    (carry : ∀ z x u, Valid dim (WordNode.dualWord P) z → Valid dim (WordNode.dualWord P) x →
      Valid dim G.tgt (z ++ u) →
      sumOver dim base'.tgt (fun u' => G.f (z ++ u) (u' ++ x) * base'.f u' []) =
        c * ((if z = x then 1 else 0) * base.f u []))
    (natG : ∀ s, IsNaturalMap Kt.dim Kt.q (Kt.pass s) G.src G.tgt G.f) :
    FormOf dim Kt (NVal.rotateOut P.length v) base'
      (NVal.smul c⁻¹ (snakeVal dim U' (WordNode.dualWord P) R G J)) := by
  have f := FormOf.rotate hdim PL h hP hv hJ hb (G := NVal.smul c⁻¹ G) hG hGt hb' (fun z x u vz vx vu => by
      show sumOver dim base'.tgt (fun u' => c⁻¹ * G.f (z ++ u) (u' ++ x) * base'.f u' []) = _
      rw [sumOver_congr _ _ fun u _ => mul_assoc _ _ _, sumOver_mul_left, carry z x u vz vx vu, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul])
    (fun s => isNaturalMap_const_mul c⁻¹ (natG s))
  refine f.congr_map hdim ?_ rfl rfl fun o i _ _ => ?_
  · show v.tgt.drop P.length ++ v.tgt.take P.length = R ++ WordNode.dualWord (WordNode.dualWord P)
    rw [hv, List.drop_left, List.take_left, dualWord_dualWord]
  · simp only [NVal.smul, snakeVal]
    rw [← sumOver_mul_left]
    refine sumOver_congr _ _ fun z _ => ?_
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun u _ => by ring

end SymPlGH.Paper.Section14Record
