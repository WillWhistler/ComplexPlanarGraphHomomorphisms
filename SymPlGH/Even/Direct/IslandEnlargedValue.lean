module

public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The value of the enlarged recipe of an island owner

Lemmas 14.22 and 14.37.

The enlarged recipe `islandJE` of an island owner reads the island tree inside the two physical rails. Its five kinds of
coupon have the entries of Lemma 14.37 (`ReplayTable.EnlargedClosureLaw`, `ReplayTable.EnlargedUnitLaw`,
`ReplayTable.EnlargedSplitLaw`, `ReplayTable.EnlargedStripLaw`, `ReplayTable.EnlargedLeafLaw`): the closure is the chart
bent to the dual letter of the current; the unit of the enlarged COPY passes the two rails and starts the strand on the
leg; the split of an enlarged leg passes the left rail to the first leg and the right rail to the second, joins the two
legs by a coevaluation and duplicates the strand of the leg; the enlarged strip is the strip of the chain with the rail
passing through its word on the left and through the dual word on the right; the enlarged leaf passes the rail through
the input word of the decoder and closes it by the evaluation.

At the rails `z` (left) and `x` (right), every enlarged piece is the plain piece followed by the passage of the rail
through its contour word, `Σ_u h^W_(x z)(r, u) t(u)`: at a leaf by the entry of the leaf coupon
(`TreeAddrs.enlargedLeaf_eval`), at a strip by the passages through `Y'`, the rest and `Y'ᵛ` joined at the two rails of
the rest (`TreeAddrs.enlargedBranch_eval`), and at the COPY by the passages of the legs joined at the coevaluations
(`TreeAddrs.enlargedBranches_rails`, `TreeAddrs.enlargedTree_eval`), by the concatenation of passages
(`wordBlock_append`). The unit and the splits of the enlarged COPY give, at a leg colour, the enlarged branches with
their rails joined by the coevaluations and all their legs of that colour (`TreeAddrs.enlargedComb_rails`), and the sum
over the leg colour is the COPY of the legs (`sum_allEqual`). At the root the closure gives the plain recipe
(`islandJE_eval`), so the enlarged recipe is the candidate of Lemma 14.22 (`islandJE_candidate`) and its owner reads the
island state (`islandOwnerJE_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The rails of enlarged legs joined by the coevaluations** (Lemma 14.37): on the colours `z₁ c₁ x₁ … zₙ cₙ xₙ` of
`n` enlarged legs, the first left rail is `z`, the right rail of every leg is the left rail of the next, and the last
right rail is `x`. -/
def railChain : ℕ → ℕ → List ℕ → Bool
  | z, x, [] => decide (z = x)
  | z, x, z₁ :: _ :: x₁ :: rest => decide (z₁ = z) && railChain x₁ x rest
  | _, _, _ => false

/-- The middle colours `c₁ … cₙ` of enlarged legs, the colours of the legs of the COPY. -/
def legMids : List ℕ → List ℕ
  | _ :: c :: _ :: rest => c :: legMids rest
  | _ => []

section Laws

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ) (s : Bool)

/-- **The entry of the closure coupon** (Lemma 14.37): the chart of a current of the shore, its letter bent to the input
`Nᵛ`. -/
def ReplayTable.EnlargedClosureLaw : Prop :=
  ∀ (N : ℕ), ∀ chart ∈ T.charts s, ∀ (tt z x : ℕ), T.alphabet.coupon (lab (.cl (T.L.strand s) N chart)) [(N,true)]
      [(T.L.strand s,true),(T.L.strand s,false)] [z,x] [tt] =
    T.alphabet.coupon chart [] [(N,false),(T.L.strand s,true),(T.L.strand s,false)] [tt,z,x] []

/-- **The entry of the unit of the enlarged COPY** (Lemma 14.37): the two rails pass, and the strand starts on the leg
by the unit of COPY. -/
def ReplayTable.EnlargedUnitLaw : Prop :=
  ∀ (z x z' c x' : ℕ), T.alphabet.coupon (lab (.cu (T.L.strand s))) [(T.L.strand s,true),(T.L.strand s,false)]
      (enlargedLegWord (T.L.strand s)) [z',c,x'] [z,x] =
    (if z' = z ∧ x' = x then 1 else 0) * T.alphabet.coupon T.L.copy [] [(T.L.strand s,true)] [c] []

/-- **The entry of the split of an enlarged leg** (Lemma 14.37, a node with two child ports): the left rail passes to
the first leg and the right rail to the second, one coevaluation joins the two legs between them, and COPY duplicates
the strand of the leg on the two legs. -/
def ReplayTable.EnlargedSplitLaw : Prop :=
  ∀ (z c x z₁ c₁ x₁ z₂ c₂ x₂ : ℕ), T.alphabet.coupon (lab (.dp (T.L.strand s))) (enlargedLegWord (T.L.strand s))
      (enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s)) [z₁,c₁,x₁,z₂,c₂,x₂] [z,c,x] =
    (if z₁ = z ∧ x₁ = z₂ ∧ x₂ = x then 1 else 0) *
      T.alphabet.coupon T.L.copy [] [(T.L.strand s,true),(T.L.strand s,true),(T.L.strand s,true)] [c,c₁,c₂] []

/-- **The entry of the enlarged strip** (Lemma 14.37): the strip of the chain on the word `Y`, the left rail
passing through `Y` from `z` to `z'` and the right rail through `Yᵛ` from `x'` to `x`. -/
def ReplayTable.EnlargedStripLaw : Prop :=
  ∀ (Y : Word) (z c x z' c' x' : ℕ) (yo yo' : List ℕ), z < T.q → c < T.q → x < T.q → z' < T.q → c' < T.q →
    x' < T.q → Valid T.alphabet.dim Y yo → Valid T.alphabet.dim (WordNode.dualWord Y) yo' →
    T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)) (yo ++ ([z',c',x'] ++ yo')) [z,c,x] =
      sumOver T.alphabet.dim Y (fun yi => sumOver T.alphabet.dim (WordNode.dualWord Y) (fun yi' =>
        wordBlock T.q (T.pass s) Y z' z yo yi *
          T.alphabet.coupon (T.strip s) []
            ([(T.L.strand s,false)] ++ (Y ++ ([(T.L.strand s,true)] ++ WordNode.dualWord Y)))
            ([c] ++ (yi ++ ([c'] ++ yi'))) [] *
          wordBlock T.q (T.pass s) (WordNode.dualWord Y) x x' yo' yi'))

/-- **The entry of the enlarged leaf** (Lemma 14.37): the passage of the rail through the input word `Z` of the decoder,
from `z` to `x`, closed by the evaluation. -/
def ReplayTable.EnlargedLeafLaw : Prop :=
  ∀ (Z : Word) (z x : ℕ) (r w : List ℕ), z < T.q → x < T.q → Valid T.alphabet.dim Z r → Valid T.alphabet.dim Z w →
    T.alphabet.coupon (lab (.dl (T.L.strand s) Z)) ([(T.L.strand s,true)] ++ (Z ++ [(T.L.strand s,false)])) Z r
        ([z] ++ (w ++ [x])) =
      wordBlock T.q (T.pass s) Z x z r w

end Laws

/-- **A map read between two rails**: summing over the colours of a word between two letters, the first fixed at `z`
and the last at `x`, reads the map at these rails. -/
theorem sumOver_rails {R : Type} [CommRing R] (dim : ℕ → ℕ) (a b : Letter) (V : Word) (z x : ℕ) (hz : z < dim a.1)
    (hx : x < dim b.1) (f g : List ℕ → R) :
    sumOver dim ([a] ++ (V ++ [b])) (fun m => f m * ((if m.take 1 = [z] then 1 else 0) *
      (g ((m.drop 1).take V.length) * (if (m.drop 1).drop V.length = [x] then 1 else 0)))) =
      sumOver dim V (fun w => f ([z] ++ (w ++ [x])) * g w) := by
  have single : ∀ (l : Letter) (F : List ℕ → R), sumOver dim [l] F = ∑ i : Fin (dim l.1), F [i.val] :=
    fun _ _ => rfl
  rw [sumOver_append_words,single,Finset.sum_eq_single ⟨z,hz⟩]
  · simp only [List.singleton_append,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      ite_true,one_mul]
    rw [sumOver_append_words]
    refine sumOver_congr dim V fun w vw => ?_
    have lw : w.length = V.length := (List.Forall₂.length_eq vw).symm
    rw [single,Finset.sum_eq_single ⟨x,hx⟩]
    · simp [← lw]
    · intro y _ hy
      have hy' : y.val ≠ x := fun h => hy (Fin.ext h)
      simp [← lw,hy']
    · simp
  · intro i _ hi
    have hi' : i.val ≠ z := fun h => hi (Fin.ext h)
    have h0 := sumOver_mul_left dim (V ++ [b]) (0 : R) (fun _ => (0 : R))
    simp only [zero_mul] at h0
    simp [hi',h0]
  · simp

/-- A product with a sum over the assignments of a word, the sum outside (the law `sumOver_mul_right'` of
`IslandSwap`, outside the imports of this module). -/
private theorem sumOver_mul_right_local {R : Type} [CommRing R] (dim : ℕ → ℕ) (w : Word) (f : List ℕ → R) (c : R) :
    sumOver dim w f * c = sumOver dim w (fun l => f l * c) := by
  rw [mul_comm,← sumOver_mul_left]
  exact sumOver_congr dim w fun l _ => mul_comm _ _

/-- **The passages around a strip of a chain** (Lemma 14.37): summed over the rails `a`, `d` of the rest of the
chain and the colour `b` of its leg, the left rail through `Y` from `z` to `a`, the rest between the rails `a` and `d`,
and the right rail through `Yv` from `d` to `x` are the passage through the whole contour word `Y Wr Yv` from `z` to
`x`. -/
theorem wordBlock_strip_rails {R : Type} [CommRing R] (dim : ℕ → ℕ) (q n : ℕ) (hnq : n = q) (h : Blocks R)
    (Y Wr Yv : Word) (z x : ℕ) (hz : z < q) (rY rM rV : List ℕ) (lY : rY.length = Y.length)
    (lM : rM.length = Wr.length) (br : List ℕ → ℕ → R) (St : List ℕ → ℕ → List ℕ → R) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        sumOver dim Wr (fun um => wordBlock q h Wr d.val a.val rM um * br um b.val) *
          sumOver dim Y (fun yi => sumOver dim Yv (fun yi' =>
            wordBlock q h Y a.val z rY yi * St yi b.val yi' * wordBlock q h Yv x d.val rV yi'))) =
      sumOver dim Y (fun uY => sumOver dim Wr (fun um => sumOver dim Yv (fun uV =>
        wordBlock q h (Y ++ (Wr ++ Yv)) x z (rY ++ (rM ++ rV)) (uY ++ (um ++ uV)) *
          ∑ b : Fin n, br um b.val * St uY b.val uV))) := by
  subst n
  -- the summand of both sides
  set P : Fin q → Fin q → Fin q → List ℕ → List ℕ → List ℕ → R := fun a b d uY um uV =>
    wordBlock q h Y a.val z rY uY * (wordBlock q h Wr d.val a.val rM um * wordBlock q h Yv x d.val rV uV) *
      (br um b.val * St uY b.val uV) with hP
  have left : ∀ a b d : Fin q,
      sumOver dim Wr (fun um => wordBlock q h Wr d.val a.val rM um * br um b.val) *
          sumOver dim Y (fun yi => sumOver dim Yv (fun yi' =>
            wordBlock q h Y a.val z rY yi * St yi b.val yi' * wordBlock q h Yv x d.val rV yi')) =
        sumOver dim Y (fun uY => sumOver dim Wr (fun um => sumOver dim Yv (fun uV => P a b d uY um uV))) := by
    intro a b d
    rw [← sumOver_mul_left]
    refine sumOver_congr dim Y fun uY _ => ?_
    rw [← sumOver_mul_left]
    have swap : sumOver dim Yv (fun uV => sumOver dim Wr (fun um => wordBlock q h Wr d.val a.val rM um * br um b.val) *
          (wordBlock q h Y a.val z rY uY * St uY b.val uV * wordBlock q h Yv x d.val rV uV)) =
        sumOver dim Yv (fun uV => sumOver dim Wr (fun um => wordBlock q h Wr d.val a.val rM um * br um b.val *
          (wordBlock q h Y a.val z rY uY * St uY b.val uV * wordBlock q h Yv x d.val rV uV))) :=
      sumOver_congr dim Yv fun uV _ => sumOver_mul_right_local dim Wr _ _
    rw [swap,sumOver_comm]
    refine sumOver_congr dim Wr fun um _ => sumOver_congr dim Yv fun uV _ => ?_
    simp only [hP]
    ring
  have expand : ∀ uY um uV : List ℕ, uY.length = Y.length → um.length = Wr.length →
      wordBlock q h (Y ++ (Wr ++ Yv)) x z (rY ++ (rM ++ rV)) (uY ++ (um ++ uV)) *
          ∑ b : Fin q, br um b.val * St uY b.val uV =
        ∑ a : Fin q, ∑ d : Fin q, ∑ b : Fin q, P a b d uY um uV := by
    intro uY um uV luY lum
    rw [wordBlock_append q h (Wr ++ Yv) x (rM ++ rV) (um ++ uV) Y z rY uY hz lY luY,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [wordBlock_append q h Yv x rV uV Wr a.val rM um a.isLt lM lum]
    simp only [Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
  have right : sumOver dim Y (fun uY => sumOver dim Wr (fun um => sumOver dim Yv (fun uV =>
        wordBlock q h (Y ++ (Wr ++ Yv)) x z (rY ++ (rM ++ rV)) (uY ++ (um ++ uV)) *
          ∑ b : Fin q, br um b.val * St uY b.val uV))) =
      sumOver dim Y (fun uY => sumOver dim Wr (fun um => sumOver dim Yv (fun uV =>
        ∑ a : Fin q, ∑ d : Fin q, ∑ b : Fin q, P a b d uY um uV))) := by
    refine sumOver_congr dim Y fun uY vY => sumOver_congr dim Wr fun um vm => sumOver_congr dim Yv fun uV _ => ?_
    exact expand uY um uV (List.Forall₂.length_eq vY).symm (List.Forall₂.length_eq vm).symm
  rw [right]
  simp only [sumOver_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => left a b d

/-- **The passages of two consecutive legs joined at a coevaluation** (Lemmas 14.7 and 14.37): summed over the colour
`x₁` of the coevaluation between them and the colour `c₁` of the first leg, the passage through the first contour word
from `z` to `x₁` and through the rest from `x₁` to `x` are the passage through the concatenation. -/
theorem wordBlock_copy_rails {R : Type} [CommRing R] (dim : ℕ → ℕ) (q n : ℕ) (hnq : n = q) (h : Blocks R)
    (W₁ W' : Word) (z x : ℕ) (hz : z < q) (r₁ r' : List ℕ) (l₁ : r₁.length = W₁.length)
    (f g : List ℕ → ℕ → R) :
    (∑ c₁ : Fin n, ∑ x₁ : Fin n,
        sumOver dim W₁ (fun u₁ => wordBlock q h W₁ x₁.val z r₁ u₁ * f u₁ c₁.val) *
          sumOver dim W' (fun u' => wordBlock q h W' x x₁.val r' u' * g u' c₁.val)) =
      sumOver dim W₁ (fun u₁ => sumOver dim W' (fun u' =>
        wordBlock q h (W₁ ++ W') x z (r₁ ++ r') (u₁ ++ u') * ∑ c₁ : Fin n, f u₁ c₁.val * g u' c₁.val)) := by
  subst n
  have right : sumOver dim W₁ (fun u₁ => sumOver dim W' (fun u' =>
        wordBlock q h (W₁ ++ W') x z (r₁ ++ r') (u₁ ++ u') * ∑ c₁ : Fin q, f u₁ c₁.val * g u' c₁.val)) =
      sumOver dim W₁ (fun u₁ => sumOver dim W' (fun u' => ∑ k : Fin q, ∑ c₁ : Fin q,
        wordBlock q h W₁ k.val z r₁ u₁ * f u₁ c₁.val * (wordBlock q h W' x k.val r' u' * g u' c₁.val))) := by
    refine sumOver_congr dim W₁ fun u₁ v₁ => sumOver_congr dim W' fun u' _ => ?_
    rw [wordBlock_append q h W' x r' u' W₁ z r₁ u₁ hz l₁ (List.Forall₂.length_eq v₁).symm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    ring
  rw [right]
  simp only [sumOver_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun k _ => ?_
  rw [sumOver_mul_right_local]
  refine sumOver_congr dim W₁ fun u₁ _ => ?_
  rw [← sumOver_mul_left]

/-- The colours of an enlarged leg followed by a word: the three colours of the leg, then those of the word. -/
theorem sumOver_enlargedLeg_append {R : Type} [CommRing R] (dim : ℕ → ℕ) (A : ℕ) (V : Word) (Φ : List ℕ → R) :
    sumOver dim (enlargedLegWord A ++ V) Φ =
      ∑ z₁ : Fin (dim A), ∑ c₁ : Fin (dim A), ∑ x₁ : Fin (dim A),
        sumOver dim V (fun o' => Φ (z₁.val :: c₁.val :: x₁.val :: o')) := by
  rw [sumOver_append_words]
  rfl

/-- The rails of a single enlarged leg: its left rail is `z` and its right rail `x`, its middle colour is the colour of
the leg. -/
theorem rails_one (R : Type) [CommRing R] (z x z₁ c₁ x₁ : ℕ) (F : List ℕ → R) :
    (if railChain z x [z₁,c₁,x₁] then (1 : R) else 0) * F (legMids [z₁,c₁,x₁]) =
      (if z₁ = z then 1 else 0) * ((if x₁ = x then 1 else 0) * F [c₁]) := by
  simp only [railChain,legMids,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h₁ : z₁ = z <;> by_cases h₂ : x₁ = x <;> simp [h₁,h₂]

/-- The rails of an enlarged leg followed by more legs: its left rail is `z`, its right rail is the left rail of the
next leg. -/
theorem rails_cons (R : Type) [CommRing R] (z x z₁ c₁ x₁ : ℕ) (o' : List ℕ) (F : List ℕ → R) :
    (if railChain z x (z₁ :: c₁ :: x₁ :: o') then (1 : R) else 0) * F (legMids (z₁ :: c₁ :: x₁ :: o')) =
      (if z₁ = z then 1 else 0) * ((if railChain x₁ x o' then 1 else 0) * F (c₁ :: legMids o')) := by
  simp only [railChain,legMids,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h₁ : z₁ = z <;> simp [h₁]

/-- **COPY of a nonempty list of colours is the sum over the colour of its legs**: summed over the colours `c`, the
indicator that every colour of the list is `c` is the indicator that its colours are equal. -/
theorem sum_allEqual {R : Type} [CommRing R] (q : ℕ) (l : List ℕ) (hl : l ≠ []) (hlt : ∀ d ∈ l, d < q) :
    (∑ c : Fin q, if ∀ d ∈ l, d = c.val then (1 : R) else 0) = if AllEqual l then 1 else 0 := by
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil l hl
  by_cases h : AllEqual l
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨d₀, hlt d₀ hd₀⟩]
    · exact ite_eq_left fun d hd => h d hd d₀ hd₀
    · intro c _ hc
      exact ite_eq_right fun hall => hc (Fin.ext (hall d₀ hd₀).symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun c _ =>
      ite_eq_right fun hall => h fun a ha b hb => (hall a ha).trans (hall b hb).symm

/-- The middle colours of valid colours of enlarged legs are colours of the strand. -/
theorem legMids_lt {dim : ℕ → ℕ} (A : ℕ) : ∀ (n : ℕ) (o : List ℕ), Valid dim (enlargedLegsWord A n) o →
    ∀ d ∈ legMids o, d < dim A
  | 0, o, vo => by
      have : o = [] := by cases vo; rfl
      subst this
      simp [legMids]
  | n + 1, o, vo => by
      obtain ⟨z₁, c₁, x₁, o', rfl, hc₁, vo'⟩ : ∃ z₁ c₁ x₁ o', o = z₁ :: c₁ :: x₁ :: o' ∧ c₁ < dim A ∧
          Valid dim (enlargedLegsWord A n) o' := by
        change Valid dim ((A, true) :: (A, true) :: (A, false) :: enlargedLegsWord A n) o at vo
        rcases vo with _ | ⟨_, vo⟩
        rcases vo with _ | ⟨hc, vo⟩
        rcases vo with _ | ⟨_, vo⟩
        exact ⟨_, _, _, _, rfl, hc, vo⟩
      intro d hd
      simp only [legMids, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hc₁
      · exact legMids_lt A n o' vo' d hd

/-- The middles of the legs of a valid assignment of the enlarged legs word have `n` entries. -/
theorem length_legMids {dim : ℕ → ℕ} (A : ℕ) : ∀ (n : ℕ) (o : List ℕ), Valid dim (enlargedLegsWord A n) o →
    (legMids o).length = n
  | 0, o, vo => by
      have : o = [] := by cases vo; rfl
      subst this
      rfl
  | n + 1, o, vo => by
      obtain ⟨z₁, c₁, x₁, o', rfl, vo'⟩ : ∃ z₁ c₁ x₁ o', o = z₁ :: c₁ :: x₁ :: o' ∧
          Valid dim (enlargedLegsWord A n) o' := by
        change Valid dim ((A, true) :: (A, true) :: (A, false) :: enlargedLegsWord A n) o at vo
        rcases vo with _ | ⟨_, vo⟩
        rcases vo with _ | ⟨_, vo⟩
        rcases vo with _ | ⟨_, vo⟩
        exact ⟨_, _, _, _, rfl, vo⟩
      simp only [legMids, List.length_cons, length_legMids A n o' vo']

section Value

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws : WordProgram) (ta : TreeAddrs)
  (ea : EnlargedAddrs) (lab : IslandShape → ℕ)

/-- **The enlarged leaf at the rails** (Lemma 14.37): at the left rail `z` and the right rail `x`, the decoder step
followed by the passage of the rail through the input word of the decoder. -/
theorem TreeAddrs.enlargedLeaf_eval {s : Bool} {word : ℕ → Word} {dec j k input : ℕ}
    (sf : ta.StrandFits ws (T.L.strand s)) (fits : ta.ChainFits ws (T.L.strand s) word j k [] input)
    (efits : ea.ChainFits ta ws (T.L.strand s) j k []) (hdl : T.EnlargedLeafLaw lab s)
    (r : List ℕ) (vr : Valid T.alphabet.dim (word input) r) (z c x : ℕ) (hz : z < T.q) (hx : x < T.q) :
    (ta.enlargedLeaf ea ws lab (T.L.strand s) dec j).eval T.alphabet ws r [z,c,x] =
      sumOver T.alphabet.dim (word input) (fun w =>
        wordBlock T.q (T.pass s) (word input) x z r w * (ta.decoderStep dec j).eval T.alphabet ws w [c]) := by
  obtain ⟨fd,fi⟩ := fits
  have dS : (ta.decoderStep dec j).src ws = [(T.L.strand s,true)] := by
    simp [TreeAddrs.decoderStep,Expr.src,sf.empty,sf.dualStrand]
  have dT : (ta.decoderStep dec j).tgt ws = word input := by
    simp [TreeAddrs.decoderStep,Expr.tgt,fi,sf.empty]
  have tT : (Expr.tensor (.identity ta.dualStrand) (.tensor (ta.decoderStep dec j) (.identity ta.strand))).tgt ws =
      [(T.L.strand s,true)] ++ (word input ++ [(T.L.strand s,false)]) := by
    simp [Expr.tgt,dT,sf.dualStrand,sf.strand]
  have lin : ws.word (ea.leafIn j) = [(T.L.strand s,true)] ++ (word input ++ [(T.L.strand s,false)]) := by
    have h : ws.word (ea.leafIn j) = [(T.L.strand s,true)] ++ (ws.word (ta.input j) ++ [(T.L.strand s,false)]) := efits
    rw [h,fi]
  have hz' : z < T.alphabet.dim (T.L.strand s,true).1 := by rw [T.dim_strand s]; exact hz
  have hx' : x < T.alphabet.dim (T.L.strand s,false).1 := by rw [T.dim_strand s]; exact hx
  unfold TreeAddrs.enlargedLeaf
  rw [Expr.eval_comp_def,ite_eq_left (tT.trans (by simp [Expr.src,lin])),tT]
  have mid : ∀ m : List ℕ,
      (Expr.tensor (.identity ta.dualStrand) (.tensor (ta.decoderStep dec j) (.identity ta.strand))).eval T.alphabet ws m
          [z,c,x] =
        (if m.take 1 = [z] then 1 else 0) * ((ta.decoderStep dec j).eval T.alphabet ws ((m.drop 1).take (word input).length)
          [c] * (if (m.drop 1).drop (word input).length = [x] then 1 else 0)) := by
    intro m
    have e := eval_midStep T.alphabet ws (ta.decoderStep dec j) ta.dualStrand ta.strand m [z] [c] [x]
      (by simp [sf.dualStrand]) (by simp [dS])
    simpa [sf.dualStrand,dT] using e
  simp only [mid]
  have rails := sumOver_rails T.alphabet.dim (T.L.strand s,true) (T.L.strand s,false) (word input) z x hz' hx'
    (fun m => Expr.eval T.alphabet ws
      (.coupon (lab (.dl (T.L.strand s) (ws.word (ta.input j)))) (ea.leafIn j) (ta.input j)) r m)
    (fun w => (ta.decoderStep dec j).eval T.alphabet ws w [c])
  rw [rails]
  refine sumOver_congr T.alphabet.dim (word input) fun w vw => ?_
  simp only [Expr.eval,lin,fi]
  rw [hdl (word input) z x r w hz hx vr vw]

/-- The strip coupon of a chain read at its leg colours `c` and `c'`: the block of the passage of its word. -/
theorem ReplayTable.strip_coupon_block {s : Bool} (Y : Word) (c c' : ℕ) (yi yi' : List ℕ)
    (vyi : Valid T.alphabet.dim Y yi) (vyi' : Valid T.alphabet.dim (WordNode.dualWord Y) yi') :
    T.alphabet.coupon (T.strip s) []
        ([(T.L.strand s,false)] ++ (Y ++ ([(T.L.strand s,true)] ++ WordNode.dualWord Y)))
        ([c] ++ (yi ++ ([c'] ++ yi'))) [] =
      wordBlock T.q (T.pass s) Y c' c yi yi'.reverse := by
  have ly' : yi'.reverse.length = Y.length := by
    rw [List.length_reverse,← List.Forall₂.length_eq vyi']
    simp [WordNode.dualWord]
  have e := stripEntry_eq' T.q (T.pass s) (T.L.strand s,false) (T.L.strand s,true) Y c c' yi yi'.reverse
    (List.Forall₂.length_eq vyi).symm ly'
  rw [List.reverse_reverse] at e
  rw [T.alphabet_coupon_strip,e]

/-- **An enlarged branch at the rails** (Lemma 14.37): at the left rail `z` and the right rail `x`, the plain
branch followed by the passage of the rail through its contour word. -/
theorem TreeAddrs.enlargedBranch_eval {s : Bool} {word : ℕ → Word} {dec j input : ℕ}
    (sf : ta.StrandFits ws (T.L.strand s)) (hleg : ws.word ea.leg = enlargedLegWord (T.L.strand s))
    (hsl : T.EnlargedStripLaw lab s) (hdl : T.EnlargedLeafLaw lab s) :
    ∀ (links : List StripLink) (k : ℕ), ta.ChainFits ws (T.L.strand s) word j k links input →
      ea.ChainFits ta ws (T.L.strand s) j k links → (∀ l ∈ links, word l.2.1 = word l.1) →
      ∀ (r : List ℕ) (z c x : ℕ), Valid T.alphabet.dim (graftWord word links input) r → z < T.q → c < T.q →
        x < T.q →
      (ta.enlargedBranch ea ws lab (T.L.strand s) dec j k links).eval T.alphabet ws r [z,c,x] =
        sumOver T.alphabet.dim (graftWord word links input) (fun u =>
          wordBlock T.q (T.pass s) (graftWord word links input) x z r u *
            (ta.branch (T.strip s) dec j k links).eval T.alphabet ws u [c])
  | [], k, fits, efits, _, r, z, c, x, vr, hz, _, hx => by
      have gw : graftWord word [] input = word input := by simp [graftWord,graftPorts,portWord]
      rw [gw] at vr ⊢
      exact ta.enlargedLeaf_eval T ws ea lab sf fits efits hdl r vr z c x hz hx
  | l :: rest, k, fits, efits, same, r, z, c, x, vr, hz, hc, hx => by
      obtain ⟨hw,hr,hf,hl,frest⟩ := fits
      obtain ⟨hout,erest⟩ := efits
      have sameR : ∀ l' ∈ rest, word l'.2.1 = word l'.1 := fun l' h => same l' (List.mem_cons_of_mem _ h)
      have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      set Y := TreeAddrs.stripPart word l with hY
      set Wr := graftWord word rest input with hWr
      have gw : graftWord word (l :: rest) input = Y ++ (Wr ++ WordNode.dualWord Y) :=
        graftWord_cons word l rest input (same l List.mem_cons_self)
      obtain ⟨-,hS,hG⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) (j := j) sf hleg (k+1) rest frest erest sameR
      have bS := ta.branch_src ws (T.strip s) dec j sf (k+1) rest
      have bT := ta.branch_tgt ws (T.strip s) dec j input word sf (k+1) rest frest sameR
      rw [gw] at vr ⊢
      -- the three parts of the output
      set rY := r.take Y.length with hrY
      set rM := (r.drop Y.length).take Wr.length with hrM
      set rV := (r.drop Y.length).drop Wr.length with hrV
      have vrY : Valid T.alphabet.dim Y rY := vr.take_append
      have vrM : Valid T.alphabet.dim Wr rM := vr.drop_append.take_append
      have vrV : Valid T.alphabet.dim (WordNode.dualWord Y) rV := vr.drop_append.drop_append
      have hrs : r = rY ++ (rM ++ rV) := by simp [hrY,hrM,hrV]
      -- the enlarged side: the strip coupon around the enlarged rest
      have typedE : (Expr.coupon (lab (.sl (T.L.strand s) (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k)).tgt ws =
          ws.word (ta.yFirst j k) ++
            ((ta.enlargedBranch ea ws lab (T.L.strand s) dec j (k+1) rest).src ws ++ ws.word (ta.yLast j k)) := by
        simp only [Expr.tgt]
        rw [hout,hS]
      have voE : Valid T.alphabet.dim (ws.word (ta.yFirst j k) ++
          ((ta.enlargedBranch ea ws lab (T.L.strand s) dec j (k+1) rest).tgt ws ++ ws.word (ta.yLast j k))) r := by
        rw [hG,hf,hl]
        exact vr
      have lhs : (ta.enlargedBranch ea ws lab (T.L.strand s) dec j k (l :: rest)).eval T.alphabet ws r [z,c,x] =
          ∑ a : Fin (T.alphabet.dim (T.L.strand s)), ∑ b : Fin (T.alphabet.dim (T.L.strand s)),
            ∑ d : Fin (T.alphabet.dim (T.L.strand s)),
              sumOver T.alphabet.dim Wr (fun um => wordBlock T.q (T.pass s) Wr d.val a.val rM um *
                (ta.branch (T.strip s) dec j (k+1) rest).eval T.alphabet ws um [b.val]) *
              sumOver T.alphabet.dim Y (fun yi => sumOver T.alphabet.dim (WordNode.dualWord Y) (fun yi' =>
                wordBlock T.q (T.pass s) Y a.val z rY yi * wordBlock T.q (T.pass s) Y b.val c yi yi'.reverse *
                  wordBlock T.q (T.pass s) (WordNode.dualWord Y) x d.val rV yi')) := by
        show (Expr.comp (.coupon (lab (.sl (T.L.strand s) (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k))
          (.tensor (.identity (ta.yFirst j k)) (.tensor (ta.enlargedBranch ea ws lab (T.L.strand s) dec j (k+1) rest)
            (.identity (ta.yLast j k))))).eval T.alphabet ws r [z,c,x] = _
        rw [Expr.eval_comp_mid T.alphabet ws _ _ _ _ typedE r [z,c,x] voE,hS,hG,hf]
        simp only [enlargedLegWord,sumOver]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        have ha : a.val < T.q := dimA ▸ a.isLt
        have hb : b.val < T.q := dimA ▸ b.isLt
        have hd : d.val < T.q := dimA ▸ d.isLt
        rw [TreeAddrs.enlargedBranch_eval sf hleg hsl hdl rest (k+1) frest erest sameR rM a.val b.val d.val vrM ha hb
          hd]
        simp only [Expr.eval,hleg,hout,hf,hl]
        rw [hsl Y z c x a.val b.val d.val rY rV hz hc hx ha hb hd vrY vrV]
        congr 1
        refine sumOver_congr _ Y fun yi vyi => sumOver_congr _ _ fun yi' vyi' => ?_
        rw [T.strip_coupon_block Y c b.val yi yi' vyi vyi']
      have rhs : sumOver T.alphabet.dim (Y ++ (Wr ++ WordNode.dualWord Y)) (fun u =>
            wordBlock T.q (T.pass s) (Y ++ (Wr ++ WordNode.dualWord Y)) x z r u *
              (ta.branch (T.strip s) dec j k (l :: rest)).eval T.alphabet ws u [c]) =
          sumOver T.alphabet.dim Y (fun uY => sumOver T.alphabet.dim Wr (fun um =>
            sumOver T.alphabet.dim (WordNode.dualWord Y) (fun uV =>
              wordBlock T.q (T.pass s) (Y ++ (Wr ++ WordNode.dualWord Y)) x z (rY ++ (rM ++ rV)) (uY ++ (um ++ uV)) *
                ∑ b : Fin (T.alphabet.dim (T.L.strand s)),
                  (ta.branch (T.strip s) dec j (k+1) rest).eval T.alphabet ws um [b.val] *
                    wordBlock T.q (T.pass s) Y b.val c uY uV.reverse))) := by
        rw [sumOver_append_words]
        refine sumOver_congr _ Y fun uY vuY => ?_
        rw [sumOver_append_words]
        refine sumOver_congr _ Wr fun um vum => sumOver_congr _ _ fun uV vuV => ?_
        rw [← hrs]
        congr 1
        have luY : uY.length = Y.length := (List.Forall₂.length_eq vuY).symm
        have lum : um.length = Wr.length := (List.Forall₂.length_eq vum).symm
        have typedP : (ta.stripStep (T.strip s) j k).tgt ws =
            ws.word (ta.yFirst j k) ++ ((ta.branch (T.strip s) dec j (k+1) rest).src ws ++ ws.word (ta.yLast j k)) := by
          simp [TreeAddrs.stripStep,Expr.tgt,hr,sf.empty,bS,hf,hl]
        have voP : Valid T.alphabet.dim (ws.word (ta.yFirst j k) ++
            ((ta.branch (T.strip s) dec j (k+1) rest).tgt ws ++ ws.word (ta.yLast j k))) (uY ++ (um ++ uV)) := by
          rw [bT,hf,hl]
          exact List.rel_append vuY (List.rel_append vum vuV)
        show (Expr.comp (ta.stripStep (T.strip s) j k) (.tensor (.identity (ta.yFirst j k))
          (.tensor (ta.branch (T.strip s) dec j (k+1) rest) (.identity (ta.yLast j k))))).eval T.alphabet ws
            (uY ++ (um ++ uV)) [c] = _
        rw [Expr.eval_comp_mid T.alphabet ws _ _ _ _ typedP (uY ++ (um ++ uV)) [c] voP,bS,bT,hf]
        rw [← luY,List.take_left,List.drop_left,← lum,List.take_left,List.drop_left]
        simp only [sumOver]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : b.val < T.q := dimA ▸ b.isLt
        congr 1
        exact ta.stripStep_eval T ws Y sf hw hr uY uV b.val c vuY vuV hb hc
      rw [lhs,rhs]
      exact wordBlock_strip_rails T.alphabet.dim T.q (T.alphabet.dim (T.L.strand s)) dimA (T.pass s) Y Wr
        (WordNode.dualWord Y) z x hz rY rM rV (List.Forall₂.length_eq vrY).symm (List.Forall₂.length_eq vrM).symm
        (fun um b => (ta.branch (T.strip s) dec j (k+1) rest).eval T.alphabet ws um [b])
        (fun yi b yi' => wordBlock T.q (T.pass s) Y b c yi yi'.reverse)

/-- **Enlarged branches side by side at the rails** (Lemma 14.37, the snake at the coevaluations): summed over the
colours of the enlarged legs, with the rails joined by the coevaluations and a weight `F` on the colours of the legs,
the enlarged branches are the plain branches followed by the passage of the rail through the contour word of the
grafts. -/
theorem TreeAddrs.enlargedBranches_rails {s : Bool} {word : ℕ → Word}
    (sf : ta.StrandFits ws (T.L.strand s)) (hleg : ws.word ea.leg = enlargedLegWord (T.L.strand s))
    (hsl : T.EnlargedStripLaw lab s) (hdl : T.EnlargedLeafLaw lab s) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] → ta.GraftsFit ws (T.L.strand s) word j gs →
      ea.GraftsFit ta ws (T.L.strand s) j gs → (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      ∀ (r : List ℕ) (z x : ℕ) (F : List ℕ → K), Valid T.alphabet.dim (graftsWord word gs) r → z < T.q →
        x < T.q →
      sumOver T.alphabet.dim (enlargedLegsWord (T.L.strand s) gs.length) (fun o =>
          (ta.enlargedBranches ea ws lab (T.L.strand s) j gs).eval T.alphabet ws r o *
            ((if railChain z x o then 1 else 0) * F (legMids o))) =
        sumOver T.alphabet.dim (graftsWord word gs) (fun u =>
          wordBlock T.q (T.pass s) (graftsWord word gs) x z r u *
            sumOver T.alphabet.dim (List.replicate gs.length (T.L.strand s,true)) (fun cs =>
              (ta.branches (T.strip s) j gs).eval T.alphabet ws u cs * F cs))
  | _, [], h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | j, [g], _, fits, efits, same, r, z, x, F, vr, hz, hx => by
      have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      have hz' : z < T.alphabet.dim (T.L.strand s) := dimA ▸ hz
      have hx' : x < T.alphabet.dim (T.L.strand s) := dimA ▸ hx
      have sameG : ∀ l ∈ g.links, word l.2.1 = word l.1 := same g List.mem_cons_self
      have gw : graftsWord word [g] = graftWord word g.links g.input := by simp [graftsWord]
      rw [gw] at vr ⊢
      have bS := ta.branch_src ws (T.strip s) g.decoder j sf 0 g.links
      have bT := ta.branch_tgt ws (T.strip s) g.decoder j g.input word sf 0 g.links fits.1 sameG
      have plain : ∀ u c, Valid T.alphabet.dim (graftWord word g.links g.input) u →
          (ta.branches (T.strip s) j [g]).eval T.alphabet ws u [c] =
            (ta.branch (T.strip s) g.decoder j 0 g.links).eval T.alphabet ws u [c] := by
        intro u c vu
        have lu : u.length = (graftWord word g.links g.input).length := (List.Forall₂.length_eq vu).symm
        simp only [TreeAddrs.branches,Expr.eval_tensor_def,bS,bT,Expr.eval_identity_def]
        rw [← lu]
        simp
      show sumOver T.alphabet.dim (enlargedLegWord (T.L.strand s) ++ []) _ = _
      rw [sumOver_enlargedLeg_append]
      simp only [sumOver,rails_one]
      rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ => by
          have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
          simp [this]) (by simp)]
      simp only [ite_true,one_mul,TreeAddrs.enlargedBranches]
      have inner : ∀ c₁ : Fin (T.alphabet.dim (T.L.strand s)),
          ∑ x₁ : Fin (T.alphabet.dim (T.L.strand s)),
            (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r [z,c₁.val,x₁.val] *
              ((if x₁.val = x then 1 else 0) * F [c₁.val]) =
            sumOver T.alphabet.dim (graftWord word g.links g.input) (fun u =>
              wordBlock T.q (T.pass s) (graftWord word g.links g.input) x z r u *
                ((ta.branch (T.strip s) g.decoder j 0 g.links).eval T.alphabet ws u [c₁.val] * F [c₁.val])) := by
        intro c₁
        rw [Finset.sum_eq_single ⟨x,hx'⟩ (fun x₁ _ hx₁ => by
            have : x₁.val ≠ x := fun e => hx₁ (Fin.ext e)
            simp [this]) (by simp)]
        rw [ite_eq_left rfl,one_mul]
        rw [ta.enlargedBranch_eval T ws ea lab sf hleg hsl hdl g.links 0 fits.1 efits.1 sameG r z c₁.val x vr hz
          (dimA ▸ c₁.isLt) hx,sumOver_mul_right_local]
        refine sumOver_congr _ _ fun u _ => ?_
        ring
      simp only [inner]
      rw [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun u vu => ?_
      rw [← Finset.mul_sum]
      congr 1
      show ∑ c₁ : Fin (T.alphabet.dim (T.L.strand s)), _ = ∑ c₁ : Fin (T.alphabet.dim (T.L.strand s,true).1), _
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      simp only [sumOver,List.replicate_zero]
      rw [plain u c₁.val vu]
  | j, g :: g' :: gs, _, fits, efits, same, r, z, x, F, vr, hz, hx => by
      have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      have hz' : z < T.alphabet.dim (T.L.strand s) := dimA ▸ hz
      obtain ⟨fg,frest⟩ := fits
      obtain ⟨eg,erest⟩ := efits
      have sameG : ∀ l ∈ g.links, word l.2.1 = word l.1 := same g List.mem_cons_self
      have sameR : ∀ g'' ∈ g' :: gs, ∀ l ∈ g''.links, word l.2.1 = word l.1 :=
        fun g'' h => same g'' (List.mem_cons_of_mem _ h)
      have gw : graftsWord word (g :: g' :: gs) = graftWord word g.links g.input ++ graftsWord word (g' :: gs) := by
        simp [graftsWord]
      rw [gw] at vr ⊢
      set Wg := graftWord word g.links g.input with hWg
      set W' := graftsWord word (g' :: gs) with hW'
      set r₁ := r.take Wg.length with hr₁
      set r' := r.drop Wg.length with hr'
      have vr₁ : Valid T.alphabet.dim Wg r₁ := vr.take_append
      have vr' : Valid T.alphabet.dim W' r' := vr.drop_append
      have hrs : r = r₁ ++ r' := (List.take_append_drop _ _).symm
      obtain ⟨-,hSg,hGg⟩ := typed_enlargedBranch ta ea ws lab (dec := g.decoder) (j := j) sf hleg 0 g.links fg eg sameG
      have bS := ta.branch_src ws (T.strip s) g.decoder j sf 0 g.links
      have bT := ta.branch_tgt ws (T.strip s) g.decoder j g.input word sf 0 g.links fg sameG
      -- the enlarged branches: the first enlarged leg, then the others
      have tens : ∀ (o : List ℕ) (z₁ c₁ x₁ : ℕ),
          (ta.enlargedBranches ea ws lab (T.L.strand s) j (g :: g' :: gs)).eval T.alphabet ws r (z₁ :: c₁ :: x₁ :: o) =
            (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r₁ [z₁,c₁,x₁] *
              (ta.enlargedBranches ea ws lab (T.L.strand s) (j+1) (g' :: gs)).eval T.alphabet ws r' o := by
        intro o z₁ c₁ x₁
        show (Expr.tensor _ _).eval T.alphabet ws r (z₁ :: c₁ :: x₁ :: o) = _
        rw [Expr.eval_tensor_def,hSg,hGg]
        rfl
      show sumOver T.alphabet.dim (enlargedLegWord (T.L.strand s) ++
        enlargedLegsWord (T.L.strand s) (g' :: gs).length) _ = _
      rw [sumOver_enlargedLeg_append]
      simp only [tens,rails_cons]
      rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ => by
          have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
          simp only [this,ite_false,zero_mul,mul_zero]
          exact sumOver_zero_gen _ _) (by simp)]
      -- the left side: the passage through the first contour word and through the rest
      have leftSide : ∀ c₁ x₁ : Fin (T.alphabet.dim (T.L.strand s)),
          sumOver T.alphabet.dim (enlargedLegsWord (T.L.strand s) (g' :: gs).length) (fun o =>
            (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r₁ [z,c₁.val,x₁.val] *
              (ta.enlargedBranches ea ws lab (T.L.strand s) (j+1) (g' :: gs)).eval T.alphabet ws r' o *
                ((if railChain x₁.val x o then 1 else 0) * F (c₁.val :: legMids o))) =
            sumOver T.alphabet.dim Wg (fun u₁ => wordBlock T.q (T.pass s) Wg x₁.val z r₁ u₁ *
              (ta.branch (T.strip s) g.decoder j 0 g.links).eval T.alphabet ws u₁ [c₁.val]) *
            sumOver T.alphabet.dim W' (fun u' => wordBlock T.q (T.pass s) W' x x₁.val r' u' *
              sumOver T.alphabet.dim (List.replicate (g' :: gs).length (T.L.strand s,true)) (fun cs' =>
                (ta.branches (T.strip s) (j+1) (g' :: gs)).eval T.alphabet ws u' cs' * F (c₁.val :: cs'))) := by
        intro c₁ x₁
        have hc₁ : c₁.val < T.q := dimA ▸ c₁.isLt
        have hx₁ : x₁.val < T.q := dimA ▸ x₁.isLt
        rw [← TreeAddrs.enlargedBranches_rails sf hleg hsl hdl (j+1) (g' :: gs) (List.cons_ne_nil _ _) frest erest sameR
          r' x₁.val x (fun cs => F (c₁.val :: cs)) vr' hx₁ hx,
          ← ta.enlargedBranch_eval T ws ea lab sf hleg hsl hdl g.links 0 fg eg sameG r₁ z c₁.val x₁.val vr₁ hz hc₁ hx₁,
          ← sumOver_mul_left]
        refine sumOver_congr _ _ fun o _ => ?_
        ring
      simp only [ite_true,one_mul]
      simp only [leftSide]
      rw [wordBlock_copy_rails T.alphabet.dim T.q (T.alphabet.dim (T.L.strand s)) dimA (T.pass s) Wg W' z x hz r₁ r'
        (List.Forall₂.length_eq vr₁).symm
        (fun u₁ c => (ta.branch (T.strip s) g.decoder j 0 g.links).eval T.alphabet ws u₁ [c])
        (fun u' c => sumOver T.alphabet.dim (List.replicate (g' :: gs).length (T.L.strand s,true)) (fun cs' =>
          (ta.branches (T.strip s) (j+1) (g' :: gs)).eval T.alphabet ws u' cs' * F (c :: cs')))]
      -- the right side: the contour word of the first graft, then the rest
      rw [sumOver_append_words,← hrs]
      refine sumOver_congr _ Wg fun u₁ vu₁ => sumOver_congr _ W' fun u' vu' => ?_
      first | refine congrArg (HMul.hMul _) ?_ | congr 1
      have lu₁ : u₁.length = Wg.length := (List.Forall₂.length_eq vu₁).symm
      show _ = sumOver T.alphabet.dim ((T.L.strand s,true) :: List.replicate (g' :: gs).length (T.L.strand s,true)) _
      simp only [sumOver]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [← sumOver_mul_left]
      refine sumOver_congr _ _ fun cs' _ => ?_
      have hB : (ta.branches (T.strip s) j (g :: g' :: gs)).eval T.alphabet ws (u₁ ++ u') (c₁.val :: cs') =
          (ta.branch (T.strip s) g.decoder j 0 g.links).eval T.alphabet ws u₁ [c₁.val] *
            (ta.branches (T.strip s) (j+1) (g' :: gs)).eval T.alphabet ws u' cs' := by
        have lu₁' : u₁.length = (graftWord word g.links g.input).length := lu₁
        show (Expr.tensor (ta.branch (T.strip s) g.decoder j 0 g.links) (ta.branches (T.strip s) (j+1) (g' :: gs))).eval
          T.alphabet ws (u₁ ++ u') (c₁.val :: cs') = _
        rw [Expr.eval_tensor_def,bS,bT]
        have e₁ : (u₁ ++ u').take (graftWord word g.links g.input).length = u₁ := by rw [← lu₁',List.take_left]
        have e₂ : (u₁ ++ u').drop (graftWord word g.links g.input).length = u' := by rw [← lu₁',List.drop_left]
        rw [e₁,e₂]
        rfl
      rw [hB]
      ring

/-- **The enlarged COPY of the legs at the rails and a leg colour** (Lemma 14.37, the splits joined at the
coevaluations): at the left rail `z`, the colour `c` of the leg and the right rail `x`, the enlarged COPY of the legs of
the grafts is the sum of the enlarged branches side by side over the colours of their enlarged legs, with the rails
joined by the coevaluations and every leg of the colour `c`. -/
theorem TreeAddrs.enlargedComb_rails {s : Bool} {word : ℕ → Word} (sf : ta.StrandFits ws (T.L.strand s))
    (hleg : ws.word ea.leg = enlargedLegWord (T.L.strand s))
    (hleg2 : ws.word ea.leg2 = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s))
    (hdp : T.EnlargedSplitLaw lab s) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] → ta.GraftsFit ws (T.L.strand s) word j gs →
      ea.GraftsFit ta ws (T.L.strand s) j gs → (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      ∀ (r : List ℕ) (z c x : ℕ), z < T.q → c < T.q → x < T.q →
      (ta.enlargedComb ea ws lab (T.L.strand s) j gs).eval T.alphabet ws r [z,c,x] =
        sumOver T.alphabet.dim (enlargedLegsWord (T.L.strand s) gs.length) (fun o =>
          (ta.enlargedBranches ea ws lab (T.L.strand s) j gs).eval T.alphabet ws r o *
            ((if railChain z x o then 1 else 0) * (if ∀ d ∈ legMids o, d = c then 1 else 0)))
  | _, [], h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | j, [g], _, _, _, _, r, z, c, x, hz, hc, hx => by
      have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      have hz' : z < T.alphabet.dim (T.L.strand s) := dimA ▸ hz
      have hc' : c < T.alphabet.dim (T.L.strand s) := dimA ▸ hc
      have hx' : x < T.alphabet.dim (T.L.strand s) := dimA ▸ hx
      show (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r [z,c,x] =
        sumOver T.alphabet.dim (enlargedLegWord (T.L.strand s) ++ []) _
      rw [sumOver_enlargedLeg_append]
      simp only [sumOver, TreeAddrs.enlargedBranches, railChain, legMids, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_singleton, forall_eq]
      rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ => by
          have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
          simp [this]) (by simp)]
      rw [Finset.sum_eq_single ⟨c,hc'⟩ (fun c₁ _ hc₁ => Finset.sum_eq_zero fun x₁ _ => by
          have : c₁.val ≠ c := fun e => hc₁ (Fin.ext e)
          simp [this]) (by simp)]
      rw [Finset.sum_eq_single ⟨x,hx'⟩ (fun x₁ _ hx₁ => by
          have : x₁.val ≠ x := fun e => hx₁ (Fin.ext e)
          simp [this]) (by simp)]
      simp
  | j, g :: g' :: gs, _, fits, efits, same, r, z, c, x, hz, hc, hx => by
      have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      have hz' : z < T.alphabet.dim (T.L.strand s) := dimA ▸ hz
      have hc' : c < T.alphabet.dim (T.L.strand s) := dimA ▸ hc
      have hx' : x < T.alphabet.dim (T.L.strand s) := dimA ▸ hx
      obtain ⟨fg,frest⟩ := fits
      obtain ⟨eg,erest⟩ := efits
      have sameG : ∀ l ∈ g.links, word l.2.1 = word l.1 := same g List.mem_cons_self
      have sameR : ∀ g'' ∈ g' :: gs, ∀ l ∈ g''.links, word l.2.1 = word l.1 :=
        fun g'' h => same g'' (List.mem_cons_of_mem _ h)
      obtain ⟨-,hSg,hGg⟩ := typed_enlargedBranch ta ea ws lab (dec := g.decoder) (j := j) sf hleg 0 g.links fg eg sameG
      obtain ⟨-,hSr,-⟩ := typed_enlargedComb ta ea ws lab sf hleg hleg2 (j+1) (g' :: gs) (List.cons_ne_nil _ _) frest
        erest sameR
      set Wg := graftWord word g.links g.input with hWg
      set r₁ := r.take Wg.length with hr₁
      set r' := r.drop Wg.length with hr'
      have copy3 : ∀ c₁ c₂ : ℕ, T.alphabet.coupon T.L.copy []
          [(T.L.strand s,true),(T.L.strand s,true),(T.L.strand s,true)] [c,c₁,c₂] [] =
          if c₁ = c ∧ c₂ = c then 1 else 0 := by
        intro c₁ c₂
        rw [T.physical.copy]
        by_cases h₁ : c₁ = c <;> by_cases h₂ : c₂ = c <;> simp [AllEqual, h₁, h₂]
      -- the split of the leg, then the first branch beside the enlarged COPY of the rest
      have lhs : (ta.enlargedComb ea ws lab (T.L.strand s) j (g :: g' :: gs)).eval T.alphabet ws r [z,c,x] =
          ∑ x₁ : Fin (T.alphabet.dim (T.L.strand s)),
            (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r₁ [z,c,x₁.val] *
              (ta.enlargedComb ea ws lab (T.L.strand s) (j+1) (g' :: gs)).eval T.alphabet ws r' [x₁.val,c,x] := by
        show (Expr.comp (.coupon (lab (.dp (T.L.strand s))) ea.leg ea.leg2)
          (.tensor (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links)
            (ta.enlargedComb ea ws lab (T.L.strand s) (j+1) (g' :: gs)))).eval T.alphabet ws r [z,c,x] = _
        have hcoup : ∀ z₁ c₁ x₁ z₂ c₂ x₂ : ℕ,
            (Expr.coupon (lab (.dp (T.L.strand s))) ea.leg ea.leg2).eval T.alphabet ws [z₁,c₁,x₁,z₂,c₂,x₂] [z,c,x] =
              (if z₁ = z ∧ x₁ = z₂ ∧ x₂ = x then 1 else 0) * (if c₁ = c ∧ c₂ = c then 1 else 0) := by
          intro z₁ c₁ x₁ z₂ c₂ x₂
          simp only [Expr.eval, hleg, hleg2]
          rw [hdp z c x z₁ c₁ x₁ z₂ c₂ x₂, copy3]
        have tens_l : ∀ z₁ c₁ x₁ z₂ c₂ x₂ : ℕ,
            (Expr.tensor (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links)
              (ta.enlargedComb ea ws lab (T.L.strand s) (j+1) (g' :: gs))).eval T.alphabet ws r [z₁,c₁,x₁,z₂,c₂,x₂] =
              (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r₁ [z₁,c₁,x₁] *
                (ta.enlargedComb ea ws lab (T.L.strand s) (j+1) (g' :: gs)).eval T.alphabet ws r' [z₂,c₂,x₂] := by
          intro z₁ c₁ x₁ z₂ c₂ x₂
          rw [Expr.eval_tensor_def,hSg,hGg]
          rfl
        rw [Expr.eval_comp_def, ite_eq_left (by simp only [Expr.tgt, Expr.src]; rw [hleg2, hSg, hSr])]
        simp only [Expr.tgt, hleg2]
        rw [sumOver_enlargedLeg_append]
        simp only [enlargedLegWord, sumOver, tens_l, hcoup]
        rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ =>
            Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun x₂ _ => by
              have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
              simp [this]) (by simp)]
        rw [Finset.sum_eq_single ⟨c,hc'⟩ (fun c₁ _ hc₁ => Finset.sum_eq_zero fun x₁ _ =>
            Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun x₂ _ => by
              have : c₁.val ≠ c := fun e => hc₁ (Fin.ext e)
              simp [this]) (by simp)]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have hx₁ : x₁.val < T.alphabet.dim (T.L.strand s) := x₁.isLt
        rw [Finset.sum_eq_single ⟨x₁.val,hx₁⟩ (fun z₂ _ hz₂ => Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero
            fun x₂ _ => by
              have : x₁.val ≠ z₂.val := fun e => hz₂ (Fin.ext e.symm)
              simp [this]) (by simp)]
        rw [Finset.sum_eq_single ⟨c,hc'⟩ (fun c₂ _ hc₂ => Finset.sum_eq_zero fun x₂ _ => by
            have : c₂.val ≠ c := fun e => hc₂ (Fin.ext e)
            simp [this]) (by simp)]
        rw [Finset.sum_eq_single ⟨x,hx'⟩ (fun x₂ _ hx₂ => by
            have : x₂.val ≠ x := fun e => hx₂ (Fin.ext e)
            simp [this]) (by simp)]
        simp
      -- the right side: the first enlarged leg, then the others
      have tens : ∀ (o : List ℕ) (z₁ c₁ x₁ : ℕ),
          (ta.enlargedBranches ea ws lab (T.L.strand s) j (g :: g' :: gs)).eval T.alphabet ws r (z₁ :: c₁ :: x₁ :: o) =
            (ta.enlargedBranch ea ws lab (T.L.strand s) g.decoder j 0 g.links).eval T.alphabet ws r₁ [z₁,c₁,x₁] *
              (ta.enlargedBranches ea ws lab (T.L.strand s) (j+1) (g' :: gs)).eval T.alphabet ws r' o := by
        intro o z₁ c₁ x₁
        show (Expr.tensor _ _).eval T.alphabet ws r (z₁ :: c₁ :: x₁ :: o) = _
        rw [Expr.eval_tensor_def,hSg,hGg]
        rfl
      rw [lhs]
      show _ = sumOver T.alphabet.dim (enlargedLegWord (T.L.strand s) ++
        enlargedLegsWord (T.L.strand s) (g' :: gs).length) _
      rw [sumOver_enlargedLeg_append]
      simp only [tens, railChain, legMids, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ => by
          have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
          simp only [this, false_and, ite_false, zero_mul, mul_zero]
          exact sumOver_zero_gen _ _) (by simp)]
      rw [Finset.sum_eq_single ⟨c,hc'⟩ (fun c₁ _ hc₁ => Finset.sum_eq_zero fun x₁ _ => by
          have : c₁.val ≠ c := fun e => hc₁ (Fin.ext e)
          simp only [this, false_and, ite_false, mul_zero]
          exact sumOver_zero_gen _ _) (by simp)]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      have hx₁ : x₁.val < T.q := dimA ▸ x₁.isLt
      rw [TreeAddrs.enlargedComb_rails sf hleg hleg2 hdp (j+1) (g' :: gs) (List.cons_ne_nil _ _) frest erest sameR r'
        x₁.val c x hx₁ hc hx, ← sumOver_mul_left]
      refine sumOver_congr _ _ fun o _ => ?_
      simp only [true_and]
      by_cases h₁ : railChain x₁.val x o = true <;> by_cases h₂ : ∀ d ∈ legMids o, d = c <;> simp [h₁, h₂]

/-- **The enlarged island tree at the rails** (Lemma 14.37, the root): at the rails `z` and `x` of the root, the plain
island tree followed by the passage of the rail through the contour word of the grafts. -/
theorem TreeAddrs.enlargedTree_eval {s : Bool} {word : ℕ → Word} {gs : List GraftedDecoder}
    (sf : ta.StrandFits ws (T.L.strand s)) (ef : ea.Fits ta ws (T.L.strand s) gs)
    (fits : ta.GraftsFit ws (T.L.strand s) word 0 gs) (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1)
    (hgs : gs ≠ []) (hlegs : ws.word ta.legs = List.replicate gs.length (T.L.strand s,true))
    (hcu : T.EnlargedUnitLaw lab s) (hdp : T.EnlargedSplitLaw lab s) (hsl : T.EnlargedStripLaw lab s)
    (hdl : T.EnlargedLeafLaw lab s)
    (r : List ℕ) (vr : Valid T.alphabet.dim (graftsWord word gs) r) (z x : ℕ) (hz : z < T.q) (hx : x < T.q) :
    (ta.enlargedTree ea ws lab (T.L.strand s) gs).eval T.alphabet ws r [z,x] =
      sumOver T.alphabet.dim (graftsWord word gs) (fun u =>
        wordBlock T.q (T.pass s) (graftsWord word gs) x z r u *
          (ta.treeExpr T.L.copy (T.strip s) gs).eval T.alphabet ws u []) := by
  have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  have hz' : z < T.alphabet.dim (T.L.strand s) := dimA ▸ hz
  have hx' : x < T.alphabet.dim (T.L.strand s) := dimA ▸ hx
  obtain ⟨-,hS,-⟩ := typed_enlargedComb ta ea ws lab sf ef.leg ef.leg2 0 gs hgs fits ef.grafts same
  have bS := ta.branches_src ws (T.strip s) sf 0 gs
  have typedC : (Expr.coupon (lab (.cu (T.L.strand s))) ea.root ea.leg).tgt ws =
      (ta.enlargedComb ea ws lab (T.L.strand s) 0 gs).src ws := by
    simp only [Expr.tgt]
    rw [ef.leg,hS]
  have left : (ta.enlargedTree ea ws lab (T.L.strand s) gs).eval T.alphabet ws r [z,x] =
      sumOver T.alphabet.dim (enlargedLegsWord (T.L.strand s) gs.length) (fun o =>
        (ta.enlargedBranches ea ws lab (T.L.strand s) 0 gs).eval T.alphabet ws r o *
          ((if railChain z x o then 1 else 0) *
            T.alphabet.coupon T.L.copy [] (List.replicate gs.length (T.L.strand s,true)) (legMids o) [])) := by
    have hcoupU : ∀ z₁ c₁ x₁ : ℕ,
        (Expr.coupon (lab (.cu (T.L.strand s))) ea.root ea.leg).eval T.alphabet ws [z₁,c₁,x₁] [z,x] =
          (if z₁ = z ∧ x₁ = x then 1 else 0) * (if AllEqual [c₁] then 1 else 0) := by
      intro z₁ c₁ x₁
      simp only [Expr.eval, ef.root, ef.leg]
      rw [hcu z x z₁ c₁ x₁, T.physical.copy]
    unfold TreeAddrs.enlargedTree
    rw [Expr.eval_comp_def,ite_eq_left typedC]
    simp only [Expr.tgt,ef.leg,enlargedLegWord,sumOver,hcoupU]
    rw [Finset.sum_eq_single ⟨z,hz'⟩ (fun z₁ _ hz₁ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun x₁ _ => by
        have : z₁.val ≠ z := fun e => hz₁ (Fin.ext e)
        simp [this]) (by simp)]
    calc _ = ∑ c₁ : Fin (T.alphabet.dim (T.L.strand s)),
          (ta.enlargedComb ea ws lab (T.L.strand s) 0 gs).eval T.alphabet ws r [z,c₁.val,x] := by
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Finset.sum_eq_single ⟨x,hx'⟩ (fun x₁ _ hx₁ => by
              have : x₁.val ≠ x := fun e => hx₁ (Fin.ext e)
              simp [this]) (by simp)]
          simp [AllEqual]
      _ = ∑ c₁ : Fin (T.alphabet.dim (T.L.strand s)),
          sumOver T.alphabet.dim (enlargedLegsWord (T.L.strand s) gs.length) (fun o =>
            (ta.enlargedBranches ea ws lab (T.L.strand s) 0 gs).eval T.alphabet ws r o *
              ((if railChain z x o then 1 else 0) * (if ∀ d ∈ legMids o, d = c₁.val then 1 else 0))) :=
          Finset.sum_congr rfl fun c₁ _ => TreeAddrs.enlargedComb_rails T ws ta ea lab sf ef.leg ef.leg2 hdp 0 gs hgs
            fits ef.grafts same r z c₁.val x hz (dimA ▸ c₁.isLt) hx
      _ = _ := by
          rw [← sumOver_finset_sum]
          refine sumOver_congr _ _ fun o vo => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, T.physical.copy]
          congr 2
          exact sum_allEqual _ (legMids o)
            (fun h => by
              have hl := length_legMids (T.L.strand s) gs.length o vo
              rw [h] at hl
              exact hgs (List.length_eq_zero_iff.mp hl.symm))
            (legMids_lt (T.L.strand s) gs.length o vo)
  rw [left,ta.enlargedBranches_rails T ws ea lab sf ef.leg hsl hdl 0 gs hgs fits ef.grafts same r z x
    (fun cs => T.alphabet.coupon T.L.copy [] (List.replicate gs.length (T.L.strand s,true)) cs []) vr hz hx]
  refine sumOver_congr _ _ fun u _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | congr 1
  unfold TreeAddrs.treeExpr
  rw [Expr.eval_comp_def,ite_eq_left (by simp only [Expr.tgt]; rw [hlegs,bS])]
  simp only [Expr.tgt,hlegs,Expr.eval,sf.empty]

/-- **The enlarged recipe has the value of the plain recipe** (Lemma 14.37): read at the port colours and the
coordinate of the current, the closure followed by the enlarged island tree is the plain recipe `islandJ` of the
island. -/
theorem islandJE_eval {s : Bool} {word : ℕ → Word} {gs : List GraftedDecoder} (ad : IslandAddrs) (N chartL : ℕ)
    (fits : ad.Fits ws N (T.L.strand s) (graftsWord word gs)) (sf : ta.StrandFits ws (T.L.strand s))
    (ef : ea.Fits ta ws (T.L.strand s) gs) (gfits : ta.GraftsFit ws (T.L.strand s) word 0 gs)
    (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) (hgs : gs ≠ [])
    (hlegs : ws.word ta.legs = List.replicate gs.length (T.L.strand s,true))
    (hcl : T.EnlargedClosureLaw lab s) (hch : chartL ∈ T.charts s) (hcu : T.EnlargedUnitLaw lab s)
    (hdp : T.EnlargedSplitLaw lab s) (hsl : T.EnlargedStripLaw lab s)
    (hdl : T.EnlargedLeafLaw lab s)
    (r : List ℕ) (vr : Valid T.alphabet.dim (graftsWord word gs) r) (tt : ℕ) (htt : tt < T.alphabet.dim N) :
    (islandJE ta ea ws lab (T.L.strand s) ad N chartL gs).eval T.alphabet ws r [tt] =
      (islandJ chartL (T.strip s) (ta.treeExpr T.L.copy (T.strip s) gs) ad).eval T.alphabet ws r [tt] := by
  have dimA : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  obtain ⟨-,hS,-⟩ := typed_enlargedTree ta ea ws lab sf ef gfits same hgs
  have tS : (ta.treeExpr T.L.copy (T.strip s) gs).src ws = [] := by
    simp [TreeAddrs.treeExpr,Expr.src,sf.empty]
  have tT : (ta.treeExpr T.L.copy (T.strip s) gs).tgt ws = graftsWord word gs := by
    simp only [TreeAddrs.treeExpr,Expr.tgt]
    exact ta.branches_tgt ws (T.strip s) word sf 0 gs gfits same
  rw [islandJ_eval T.alphabet ws chartL (T.strip s) _ fits tS tT r tt vr htt]
  have typedJ : (Expr.coupon (lab (.cl (T.L.strand s) N chartL)) ad.input ea.root).tgt ws =
      (ta.enlargedTree ea ws lab (T.L.strand s) gs).src ws := by
    simp only [Expr.tgt]
    rw [ef.root,hS]
  unfold islandJE
  rw [Expr.eval_comp_def,ite_eq_left typedJ]
  simp only [Expr.tgt,ef.root,sumOver]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  have hz : z.val < T.q := dimA ▸ z.isLt
  have hx : x.val < T.q := dimA ▸ x.isLt
  rw [ta.enlargedTree_eval T ws ea lab sf ef gfits same hgs hlegs hcu hdp hsl hdl r vr z.val x.val hz
    hx]
  simp only [Expr.eval,fits.input,ef.root]
  rw [hcl N chartL hch tt z.val x.val,mul_comm]
  congr 1
  refine sumOver_congr _ _ fun u vu => ?_
  rw [T.alphabet_coupon_strip,stripEntry_eq' T.q (T.pass s) _ _ _ z.val x.val r u
    (List.Forall₂.length_eq vr).symm (List.Forall₂.length_eq vu).symm]

/-- **The owner with the enlarged recipe reads the island state** (Lemmas 14.22 and 14.37): fed by the vacuum `ω` whose
current contains the individual range of `ψ`, the owner whose core is the enlarged recipe reads `ψ` at every valid
assignment of the contour word. -/
theorem islandOwnerJE_eval {X : T.FoldedExtraction} {s : Bool} (I : T.IslandCompletion X s) (ω : ℕ)
    (hω : ω ∈ T.vacua s) {word : ℕ → Word} {gs : List GraftedDecoder}
    (old : ∀ a ∈ graftsWord word gs, a.1 ∈ T.oldLetters) (ψ : List ℕ → K)
    (range : IslandRangeConj T X s I.chart ω (graftsWord word gs) ψ)
    (hΨ : ∀ u, Valid T.alphabet.dim (graftsWord word gs) u →
      (ta.treeExpr T.L.copy (T.strip s) gs).eval T.alphabet ws u [] = ψ u)
    (ad : IslandAddrs) (fits : ad.Fits ws (X.vacLetter ω) (T.L.strand s) (graftsWord word gs))
    (sf : ta.StrandFits ws (T.L.strand s)) (ef : ea.Fits ta ws (T.L.strand s) gs)
    (gfits : ta.GraftsFit ws (T.L.strand s) word 0 gs) (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1)
    (hgs : gs ≠ []) (hlegs : ws.word ta.legs = List.replicate gs.length (T.L.strand s,true))
    (hcl : T.EnlargedClosureLaw lab s) (hcu : T.EnlargedUnitLaw lab s)
    (hdp : T.EnlargedSplitLaw lab s) (hsl : T.EnlargedStripLaw lab s)
    (hdl : T.EnlargedLeafLaw lab s)
    (e src tgt : ℕ) (he : ws.word e = []) (hs : ws.word src = []) (htg : ws.word tgt = [(X.vacLetter ω,true)])
    (r : List ℕ) (vr : Valid T.alphabet.dim (graftsWord word gs) r) :
    (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws lab (T.L.strand s) ad (X.vacLetter ω) (I.chartRaw ω) gs)).eval T.alphabet ws r [] =
      ψ r := by
  have tS : (ta.treeExpr T.L.copy (T.strip s) gs).src ws = [] := by
    simp [TreeAddrs.treeExpr,Expr.src,sf.empty]
  have tT : (ta.treeExpr T.L.copy (T.strip s) gs).tgt ws = graftsWord word gs := by
    simp only [TreeAddrs.treeExpr,Expr.tgt]
    exact ta.branches_tgt ws (T.strip s) word sf 0 gs gfits same
  have hsrcE := (typed_islandJE ta ea ws lab ad (I.chartRaw ω) fits.input sf ef gfits same hgs).2.1
  rw [islandOwner_value (T := T) (s := s) ω (X.vacLetter ω) ws e src tgt _ he hs htg hsrcE r,
    ← islandOwnerJ_eval I ω hω (graftsWord word gs) old _ ψ range ws ad fits tS tT hΨ e src tgt he hs htg r vr,
    islandOwner_value (T := T) (s := s) ω (X.vacLetter ω) ws e src tgt _ he hs htg
      (islandJ_src ws (I.chartRaw ω) (T.strip s) _ fits) r]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [islandJE_eval T ws ta ea lab ad (X.vacLetter ω) (I.chartRaw ω) fits sf ef gfits same hgs hlegs hcl
    (I.chartRawMem ω hω) hcu hdp hsl hdl r vr t.val t.isLt]

end Value

end SymPlGH.Record.Direct
