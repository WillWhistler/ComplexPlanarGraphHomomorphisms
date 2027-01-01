module

public import SymPlGH.Even.Direct.White.WhitePetalFuseTable

/-!
# Maps that feed vacua and maps that carry them across a word

See Section 14. The normal form keeps the vacua of an owner on the input side
of its map. Two properties of maps between words of vacua are used:

* `FeedsVacua W' W G v' v c`: the map `G : W' → W` carries the state `v'` to `c · v`
  (`Σ_(u') G(u, u') v'(u') = c v(u)`); such maps compose (`FeedsVacua.comp`) and are juxtaposed (`FeedsVacua.tensor`);
* `CarriesVacua W' X W G v' v c`: the map `G : W' X → X W` moves the state `v'` across the word `X` and turns it into
  `c · v` (`Σ_(u') G(z u, u' x) v'(u') = c [z = x] v(u)`), the property of a transport on a vacuum (Section 14); two of
  them in turn carry the juxtaposed states (`CarriesVacua.pair`), and one fed by a state on `X` feeds the juxtaposed
  states (`CarriesVacua.feeds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Vacua

variable {K : Type} [CommRing K] (dim : ℕ → ℕ)

/-- **A map feeds vacua**: `G : W' → W` carries the state `v'` of `W'` to `c` times the state `v` of `W`. -/
def FeedsVacua (W' W : Word) (G : List ℕ → List ℕ → K) (v' v : List ℕ → K) (c : K) : Prop :=
  ∀ u, Valid dim W u → sumOver dim W' (fun u' => G u u' * v' u') = c * v u

/-- **A map carries vacua across a word**: `G : W' X → X W` moves the state `v'` of `W'` across `X` and turns it into
`c` times the state `v` of `W`. -/
def CarriesVacua (W' X W : Word) (G : List ℕ → List ℕ → K) (v' v : List ℕ → K) (c : K) : Prop :=
  ∀ z x u, Valid dim X z → Valid dim X x → Valid dim W u →
    sumOver dim W' (fun u' => G (z ++ u) (u' ++ x) * v' u') = c * (if z = x then 1 else 0) * v u

variable {dim}

/-- A constant factor on the right leaves the sum. -/
theorem fuseSum_mul_right (W : Word) (f : List ℕ → K) (c : K) :
    sumOver dim W (fun l => f l * c) = sumOver dim W f * c := by
  rw [mul_comm,← sumOver_mul_left]
  exact sumOver_congr dim W fun l _ => mul_comm _ _

/-- The identity feeds every state to itself. -/
theorem feedsVacua_identity (W : Word) (v : List ℕ → K) :
    FeedsVacua dim W W (fun o i => if o = i then 1 else 0) v v 1 := by
  intro u vu
  rw [MagicBlocks.sumOver_delta dim W u vu v,one_mul]

/-- **Composites feed composites.** -/
theorem FeedsVacua.comp {W₀ W₁ W₂ : Word} {F G : List ℕ → List ℕ → K} {v₀ v₁ v₂ : List ℕ → K} {c₁ c₂ : K}
    (hF : FeedsVacua dim W₀ W₁ F v₀ v₁ c₁) (hG : FeedsVacua dim W₁ W₂ G v₁ v₂ c₂) :
    FeedsVacua dim W₀ W₂ (fun o i => sumOver dim W₁ (fun m => G o m * F m i)) v₀ v₂ (c₁ * c₂) := by
  intro u vu
  calc sumOver dim W₀ (fun u' => sumOver dim W₁ (fun m => G u m * F m u') * v₀ u')
      = sumOver dim W₀ (fun u' => sumOver dim W₁ (fun m => G u m * (F m u' * v₀ u'))) :=
        sumOver_congr dim W₀ fun u' _ => by
          rw [← fuseSum_mul_right]
          exact sumOver_congr dim W₁ fun m _ => by ring
    _ = sumOver dim W₁ (fun m => G u m * sumOver dim W₀ (fun u' => F m u' * v₀ u')) := by
        rw [sumOver_comm]
        exact sumOver_congr dim W₁ fun m _ => by rw [sumOver_mul_left]
    _ = sumOver dim W₁ (fun m => G u m * (c₁ * v₁ m)) :=
        sumOver_congr dim W₁ fun m vm => by rw [hF m vm]
    _ = c₁ * c₂ * v₂ u := by
        rw [show (fun m => G u m * (c₁ * v₁ m)) = fun m => c₁ * (G u m * v₁ m) from funext fun m => by ring,
          sumOver_mul_left,hG u vu]
        ring

/-- **Juxtaposed maps feed juxtaposed states.** -/
theorem FeedsVacua.tensor {W₁' W₁ W₂' W₂ : Word} {F G : List ℕ → List ℕ → K} {v₁' v₁ v₂' v₂ : List ℕ → K}
    {c₁ c₂ : K} (hF : FeedsVacua dim W₁' W₁ F v₁' v₁ c₁) (hG : FeedsVacua dim W₂' W₂ G v₂' v₂ c₂) :
    FeedsVacua dim (W₁' ++ W₂') (W₁ ++ W₂)
      (fun o i => F (o.take W₁.length) (i.take W₁'.length) * G (o.drop W₁.length) (i.drop W₁'.length))
      (fun x => v₁' (x.take W₁'.length) * v₂' (x.drop W₁'.length))
      (fun x => v₁ (x.take W₁.length) * v₂ (x.drop W₁.length)) (c₁ * c₂) := by
  intro u vu
  rw [sumOver_append_words]
  calc sumOver dim W₁' (fun x => sumOver dim W₂' (fun y =>
        F (u.take W₁.length) ((x ++ y).take W₁'.length) * G (u.drop W₁.length) ((x ++ y).drop W₁'.length) *
          (v₁' ((x ++ y).take W₁'.length) * v₂' ((x ++ y).drop W₁'.length))))
      = sumOver dim W₁' (fun x => (F (u.take W₁.length) x * v₁' x) *
          sumOver dim W₂' (fun y => G (u.drop W₁.length) y * v₂' y)) := by
        refine sumOver_congr dim W₁' fun x vx => ?_
        have lx := fuseValid_length vx
        rw [← sumOver_mul_left]
        refine sumOver_congr dim W₂' fun y _ => ?_
        rw [List.take_left' lx,List.drop_left' lx]
        ring
    _ = c₁ * c₂ * (v₁ (u.take W₁.length) * v₂ (u.drop W₁.length)) := by
        rw [fuseSum_mul_right,hF _ vu.take_append,hG _ vu.drop_append]
        ring

/-- A feeding map may be scaled and read through agreeing states. -/
theorem FeedsVacua.congr {W' W : Word} {G G' : List ℕ → List ℕ → K} {v' v w' w : List ℕ → K} {c c' : K}
    (h : FeedsVacua dim W' W G v' v c) (sG : ∀ o i, Valid dim W o → Valid dim W' i → G o i = G' o i)
    (sv' : ∀ i, Valid dim W' i → v' i = w' i) (sv : ∀ o, Valid dim W o → v o = w o) (sc : c = c') :
    FeedsVacua dim W' W G' w' w c' := by
  intro u vu
  rw [← sv u vu,← sc,← h u vu]
  exact sumOver_congr dim W' fun u' vu' => by rw [sG u u' vu vu',sv' u' vu']

/-- Feeding vacua can be transported along equal words. -/
theorem FeedsVacua.cast {W' W W₁' W₁ : Word} {G : List ℕ → List ℕ → K} {v' v : List ℕ → K} {c : K}
    (h : FeedsVacua dim W' W G v' v c) (e' : W' = W₁') (e : W = W₁) : FeedsVacua dim W₁' W₁ G v' v c := by
  subst e' e
  exact h

/-- **A carrying map fed by a state on the crossed word feeds the juxtaposed states** (the transport on two vacua,
Section 14): contracting the crossed word with a state `w` gives `Σ_(u' x) G(z u, u' x) v'(u') w(x) = c w(z) v(u)`. -/
theorem CarriesVacua.feeds {W' X W : Word} {G : List ℕ → List ℕ → K} {v' v w : List ℕ → K} {c : K}
    (h : CarriesVacua dim W' X W G v' v c) :
    FeedsVacua dim (W' ++ X) (X ++ W) G (fun y => v' (y.take W'.length) * w (y.drop W'.length))
      (fun y => w (y.take X.length) * v (y.drop X.length)) c := by
  intro o vo
  have vz := vo.take_append
  have vu := vo.drop_append
  rw [sumOver_append_words]
  calc sumOver dim W' (fun u' => sumOver dim X (fun x => G o (u' ++ x) *
        (v' ((u' ++ x).take W'.length) * w ((u' ++ x).drop W'.length))))
      = sumOver dim X (fun x => w x * sumOver dim W' (fun u' =>
          G (o.take X.length ++ o.drop X.length) (u' ++ x) * v' u')) := by
        rw [← sumOver_comm]
        refine sumOver_congr dim X fun x _ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr dim W' fun u' vu' => ?_
        have lu := fuseValid_length vu'
        rw [List.take_left' lu,List.drop_left' lu,List.take_append_drop]
        ring
    _ = sumOver dim X (fun x => w x * (c * (if o.take X.length = x then 1 else 0) * v (o.drop X.length))) :=
        sumOver_congr dim X fun x vx => by rw [h _ x _ vz vx vu]
    _ = c * (w (o.take X.length) * v (o.drop X.length)) := by
        rw [← MagicBlocks.sumOver_delta dim X (o.take X.length) vz (fun x => c * (w x * v (o.drop X.length)))]
        refine sumOver_congr dim X fun x _ => ?_
        by_cases e : o.take X.length = x
        · subst e; simp; ring
        · simp [e]

/-- The composite of two carrying maps read on split assignments: the crossed word between them is summed. -/
theorem carriesPair_point {W₁' W₁ W₂ X : Word} (G₁ G₂ : List ℕ → List ℕ → K) (z u₁ u₂ u₁' u₂' x : List ℕ)
    (lz : z.length = X.length) (lu₁ : u₁.length = W₁.length) (lu₁' : u₁'.length = W₁'.length)
    (vu₂ : Valid dim W₂ u₂) (vu₁' : Valid dim W₁' u₁') :
    sumOver dim ((W₁' ++ X) ++ W₂) (fun m =>
        (G₁ ((z ++ (u₁ ++ u₂)).take (X ++ W₁).length) (m.take (W₁' ++ X).length) *
          (if (z ++ (u₁ ++ u₂)).drop (X ++ W₁).length = m.drop (W₁' ++ X).length then 1 else 0)) *
        ((if m.take W₁'.length = ((u₁' ++ u₂') ++ x).take W₁'.length then 1 else 0) *
          G₂ (m.drop W₁'.length) (((u₁' ++ u₂') ++ x).drop W₁'.length))) =
      sumOver dim X (fun y => G₁ (z ++ u₁) (u₁' ++ y) * G₂ (y ++ u₂) (u₂' ++ x)) := by
  have lzu : (z ++ u₁).length = (X ++ W₁).length := by simp [lz,lu₁]
  have e1 : (z ++ (u₁ ++ u₂)).take (X ++ W₁).length = z ++ u₁ := by rw [← List.append_assoc,List.take_left' lzu]
  have e2 : (z ++ (u₁ ++ u₂)).drop (X ++ W₁).length = u₂ := by rw [← List.append_assoc,List.drop_left' lzu]
  have e3 : ((u₁' ++ u₂') ++ x).take W₁'.length = u₁' := by rw [List.append_assoc,List.take_left' lu₁']
  have e4 : ((u₁' ++ u₂') ++ x).drop W₁'.length = u₂' ++ x := by rw [List.append_assoc,List.drop_left' lu₁']
  rw [e1,e2,e3,e4,sumOver_append_words,sumOver_append_words]
  calc sumOver dim W₁' (fun a => sumOver dim X (fun y => sumOver dim W₂ (fun b =>
        (G₁ (z ++ u₁) (((a ++ y) ++ b).take (W₁' ++ X).length) *
          (if u₂ = ((a ++ y) ++ b).drop (W₁' ++ X).length then 1 else 0)) *
        ((if ((a ++ y) ++ b).take W₁'.length = u₁' then 1 else 0) *
          G₂ (((a ++ y) ++ b).drop W₁'.length) (u₂' ++ x)))))
      = sumOver dim W₁' (fun a => (if u₁' = a then 1 else 0) *
          sumOver dim X (fun y => G₁ (z ++ u₁) (a ++ y) * G₂ (y ++ u₂) (u₂' ++ x))) := by
        refine sumOver_congr dim W₁' fun a va => ?_
        have la := fuseValid_length va
        rw [← sumOver_mul_left]
        refine sumOver_congr dim X fun y vy => ?_
        have ly := fuseValid_length vy
        have lay : (a ++ y).length = (W₁' ++ X).length := by simp [la,ly]
        have point : ∀ b, Valid dim W₂ b →
            (G₁ (z ++ u₁) (((a ++ y) ++ b).take (W₁' ++ X).length) *
              (if u₂ = ((a ++ y) ++ b).drop (W₁' ++ X).length then (1 : K) else 0)) *
            ((if ((a ++ y) ++ b).take W₁'.length = u₁' then 1 else 0) *
              G₂ (((a ++ y) ++ b).drop W₁'.length) (u₂' ++ x)) =
            (if u₂ = b then 1 else 0) * ((if u₁' = a then 1 else 0) * (G₁ (z ++ u₁) (a ++ y) * G₂ (y ++ b) (u₂' ++ x))) := by
          intro b _
          rw [List.take_left' lay,List.drop_left' lay,List.append_assoc,List.take_left' la,List.drop_left' la]
          by_cases h : a = u₁'
          · subst h; simp
          · simp [h,Ne.symm h]
        rw [sumOver_congr dim W₂ point,MagicBlocks.sumOver_delta dim W₂ u₂ vu₂]
    _ = sumOver dim X (fun y => G₁ (z ++ u₁) (u₁' ++ y) * G₂ (y ++ u₂) (u₂' ++ x)) :=
        MagicBlocks.sumOver_delta dim W₁' u₁' vu₁' _

/-- **Two carrying maps in turn carry the juxtaposed states** (Section 14, one factor at a time): a map whose entries
on split assignments are the composite of `G₂` (moving its state across `X` beside the input of `G₁`) and `G₁`, summed
over the crossed word between them, carries the juxtaposed states. -/
theorem CarriesVacua.pair {W₁' W₁ W₂' W₂ X : Word} {G₁ G₂ Gc : List ℕ → List ℕ → K} {v₁' v₁ v₂' v₂ : List ℕ → K}
    {c₁ c₂ : K} (h₁ : CarriesVacua dim W₁' X W₁ G₁ v₁' v₁ c₁) (h₂ : CarriesVacua dim W₂' X W₂ G₂ v₂' v₂ c₂)
    (point : ∀ z u₁ u₂ u₁' u₂' x, Valid dim X z → Valid dim W₁ u₁ → Valid dim W₂ u₂ → Valid dim W₁' u₁' →
      Valid dim W₂' u₂' → Valid dim X x →
      Gc (z ++ (u₁ ++ u₂)) ((u₁' ++ u₂') ++ x) = sumOver dim X (fun y => G₁ (z ++ u₁) (u₁' ++ y) * G₂ (y ++ u₂) (u₂' ++ x))) :
    CarriesVacua dim (W₁' ++ W₂') X (W₁ ++ W₂) Gc
      (fun x => v₁' (x.take W₁'.length) * v₂' (x.drop W₁'.length))
      (fun x => v₁ (x.take W₁.length) * v₂ (x.drop W₁.length)) (c₁ * c₂) := by
  intro z x u vz vx vu
  obtain ⟨u₁,u₂,rfl,vu₁,vu₂⟩ : ∃ u₁ u₂, u = u₁ ++ u₂ ∧ Valid dim W₁ u₁ ∧ Valid dim W₂ u₂ :=
    ⟨u.take W₁.length,u.drop W₁.length,(List.take_append_drop _ _).symm,vu.take_append,vu.drop_append⟩
  have lu₁ := fuseValid_length vu₁
  simp only [List.take_left' lu₁,List.drop_left' lu₁]
  calc _ = sumOver dim W₁' (fun u₁' => sumOver dim W₂' (fun u₂' => sumOver dim X (fun y =>
          (G₁ (z ++ u₁) (u₁' ++ y) * v₁' u₁') * (G₂ (y ++ u₂) (u₂' ++ x) * v₂' u₂')))) := by
        rw [sumOver_append_words]
        refine sumOver_congr dim W₁' fun u₁' vu₁' => sumOver_congr dim W₂' fun u₂' vu₂' => ?_
        have lu₁' := fuseValid_length vu₁'
        rw [List.take_left' lu₁',List.drop_left' lu₁',point z u₁ u₂ u₁' u₂' x vz vu₁ vu₂ vu₁' vu₂' vx,
          ← fuseSum_mul_right]
        exact sumOver_congr dim X fun y _ => by ring
    _ = sumOver dim X (fun y => sumOver dim W₁' (fun u₁' => G₁ (z ++ u₁) (u₁' ++ y) * v₁' u₁') *
          sumOver dim W₂' (fun u₂' => G₂ (y ++ u₂) (u₂' ++ x) * v₂' u₂')) := by
        rw [show (fun u₁' => sumOver dim W₂' (fun u₂' => sumOver dim X (fun y =>
            (G₁ (z ++ u₁) (u₁' ++ y) * v₁' u₁') * (G₂ (y ++ u₂) (u₂' ++ x) * v₂' u₂')))) =
            fun u₁' => sumOver dim X (fun y => sumOver dim W₂' (fun u₂' =>
              (G₁ (z ++ u₁) (u₁' ++ y) * v₁' u₁') * (G₂ (y ++ u₂) (u₂' ++ x) * v₂' u₂'))) from
          funext fun u₁' => sumOver_comm dim W₂' X _]
        rw [sumOver_comm]
        refine sumOver_congr dim X fun y _ => ?_
        rw [← fuseSum_mul_right]
        refine sumOver_congr dim W₁' fun u₁' _ => ?_
        rw [← sumOver_mul_left]
    _ = sumOver dim X (fun y => (c₁ * (if z = y then 1 else 0) * v₁ u₁) * (c₂ * (if y = x then 1 else 0) * v₂ u₂)) :=
        sumOver_congr dim X fun y vy => by rw [h₁ z y u₁ vz vy vu₁,h₂ y x u₂ vy vx vu₂]
    _ = sumOver dim X (fun y => (if z = y then 1 else 0) * (c₁ * c₂ * (if y = x then 1 else 0) * (v₁ u₁ * v₂ u₂))) :=
        sumOver_congr dim X fun y _ => by ring
    _ = c₁ * c₂ * (if z = x then 1 else 0) * (v₁ u₁ * v₂ u₂) := MagicBlocks.sumOver_delta dim X z vz _

end Vacua

end SymPlGH.Record.Direct
