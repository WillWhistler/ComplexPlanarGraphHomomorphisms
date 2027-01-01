module

public import SymPlGH.Even.Direct.White.WhitePetalFuseDen

/-!
# Rotating the output of a map past its input, and closing a cap

See Section 14. A map `J : U → P R` whose input `U` carries vacua is
turned into a map `U' → R P` by the snake of `P` together with a transport of the input across `Pᵛ`: the cup of `Pᵛ` is
created beside the input `U'`, a map `T : U' Pᵛ → Pᵛ U` moves the input across `Pᵛ`, `J` acts between the identities of
`Pᵛ` and `P`, and the cap of `P` closes `Pᵛ` against the first output of `J` (`rotPastE`, `den_rotPastE`):

  `J'(r p, u') = Σ_(z, u) T(z u, u' pᵛ) J(zᵛ r, u)`.

A cap of a word and its dual at a position of the output closes them by the genuine cap (`capAtE`, `den_capAtE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Snake

variable {K : Type} [CommRing K] {A : Alphabet K} {ws : WordProgram}

/-- **The rotation of the first output word of a map past its input**: the cup of `Pᵛ` (at `a'`) beside the identity of
the input `U'` (at `us`), the map `T : U' Pᵛ → Pᵛ U`, the map `J : U → P R` between the identities of `Pᵛ` and `P` (at
`a`), and the cap of `P` beside the identities of `R` (at `rs`) and `P`. -/
def rotPastE (e₀ a a' : ℕ) (us rs : List ℕ) (T J : Expr) : Expr :=
  .comp (.comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
      (.tensor (.identity a') (.tensor J (.identity a))))
    (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a)))

/-- Rotating past reads addresses below `n` when its parts do. -/
theorem rotPastE_within {e₀ a a' n : ℕ} {us rs : List ℕ} {T J : Expr} (h₀ : e₀ < n) (ha : a < n) (ha' : a' < n)
    (hus : ∀ x ∈ us, x < n) (hrs : ∀ x ∈ rs, x < n) (hT : T.Within n) (hJ : J.Within n) :
    (rotPastE e₀ a a' us rs T J).Within n :=
  ⟨⟨⟨⟨idsE_within h₀ us hus,ha'⟩,⟨hT,ha⟩⟩,⟨ha',⟨hJ,ha⟩⟩⟩,⟨ha,⟨idsE_within h₀ rs hrs,ha⟩⟩⟩

/-- The first layer of the snake: the input beside the cup of `Pᵛ`, summed against a map on `(U' Pᵛ) P`. -/
theorem snake_layer₁ {U' Q P : Word} (dQ : WordNode.dualWord Q = P) (H : List ℕ → K) (i : List ℕ)
    (vi : Valid A.dim U' i) :
    sumOver A.dim ((U' ++ Q) ++ P) (fun m => H m *
        ((if m.take U'.length = i.take U'.length then 1 else 0) *
          (if (m.drop U'.length).drop Q.length = ((m.drop U'.length).take Q.length).reverse then 1 else 0))) =
      sumOver A.dim Q (fun z => H ((i ++ z) ++ z.reverse)) := by
  have li := fuseValid_length vi
  rw [sumOver_append_words,sumOver_append_words,List.take_of_length_le (le_of_eq li)]
  have step : ∀ x, Valid A.dim U' x → sumOver A.dim Q (fun z => sumOver A.dim P (fun y => H ((x ++ z) ++ y) *
      ((if ((x ++ z) ++ y).take U'.length = i then 1 else 0) *
        (if (((x ++ z) ++ y).drop U'.length).drop Q.length =
          ((((x ++ z) ++ y).drop U'.length).take Q.length).reverse then 1 else 0)))) =
      (if i = x then 1 else 0) * sumOver A.dim Q (fun z => H ((x ++ z) ++ z.reverse)) := by
    intro x vx
    have lx := fuseValid_length vx
    rw [← sumOver_mul_left]
    refine sumOver_congr A.dim Q fun z vz => ?_
    have lz := fuseValid_length vz
    have vzr : Valid A.dim P z.reverse := by rw [← dQ]; exact valid_dualWord_reverse vz
    have inner : ∀ y, Valid A.dim P y → H ((x ++ z) ++ y) *
        ((if ((x ++ z) ++ y).take U'.length = i then (1 : K) else 0) *
          (if (((x ++ z) ++ y).drop U'.length).drop Q.length =
            ((((x ++ z) ++ y).drop U'.length).take Q.length).reverse then 1 else 0)) =
        (if i = x then 1 else 0) * H ((x ++ z) ++ y) * (if y = z.reverse then 1 else 0) := by
      intro y _
      have e1 : ((x ++ z) ++ y).take U'.length = x := by rw [List.append_assoc,List.take_left' lx]
      have e2 : ((x ++ z) ++ y).drop U'.length = z ++ y := by rw [List.append_assoc,List.drop_left' lx]
      rw [e1,e2,List.drop_left' lz,List.take_left' lz]
      by_cases h : x = i
      · subst h; simp
      · simp [h,Ne.symm h]
    rw [sumOver_congr A.dim P inner,sumOver_delta_right A.dim P z.reverse vzr]
  rw [sumOver_congr A.dim U' step,MagicBlocks.sumOver_delta A.dim U' i vi]

/-- The second layer of the snake: the transport of the input across `Pᵛ` read at the cup. -/
theorem snake_layer₂ {U' Q U : Word} (G : List ℕ → List ℕ → K) (m i z : List ℕ) (li : i.length = U'.length)
    (lz : z.length = Q.length) :
    G (m.take (Q ++ U).length) (((i ++ z) ++ z.reverse).take (U' ++ Q).length) *
        (if m.drop (Q ++ U).length = ((i ++ z) ++ z.reverse).drop (U' ++ Q).length then 1 else 0) =
      G (m.take (Q ++ U).length) (i ++ z) * (if m.drop (Q ++ U).length = z.reverse then 1 else 0) := by
  have l : (i ++ z).length = (U' ++ Q).length := by simp [li,lz]
  rw [List.take_left' l,List.drop_left' l]

/-- The third layer of the snake: the map `J` between the identities of `Pᵛ` and `P`, summed against the transported
input. -/
theorem snake_layer₃ {Q U P : Word} (dQ : WordNode.dualWord Q = P) (F G : List ℕ → List ℕ → K) (w mid e i : List ℕ)
    (vw : Valid A.dim Q w) (ve : Valid A.dim P e) :
    sumOver A.dim ((Q ++ U) ++ P) (fun m =>
        ((if w = m.take Q.length then 1 else 0) *
          (F mid ((m.drop Q.length).take U.length) *
            (if e = (m.drop Q.length).drop U.length then 1 else 0))) *
        sumOver A.dim Q (fun z => G (m.take (Q ++ U).length) (i ++ z) *
          (if m.drop (Q ++ U).length = z.reverse then 1 else 0))) =
      sumOver A.dim U (fun u => F mid u * G (w ++ u) (i ++ e.reverse)) := by
  have lw := fuseValid_length vw
  have ve' : Valid A.dim Q e.reverse := by
    have := valid_dualWord_reverse ve
    rwa [← dQ,dualWord_dualWord] at this
  rw [sumOver_append_words,sumOver_append_words]
  have step : ∀ x, Valid A.dim Q x → sumOver A.dim U (fun u => sumOver A.dim P (fun y =>
      ((if w = ((x ++ u) ++ y).take Q.length then 1 else 0) *
        (F mid ((((x ++ u) ++ y).drop Q.length).take U.length) *
          (if e = (((x ++ u) ++ y).drop Q.length).drop U.length then 1 else 0))) *
      sumOver A.dim Q (fun z => G (((x ++ u) ++ y).take (Q ++ U).length) (i ++ z) *
        (if ((x ++ u) ++ y).drop (Q ++ U).length = z.reverse then 1 else 0)))) =
      (if w = x then 1 else 0) * sumOver A.dim U (fun u => F mid u * G (x ++ u) (i ++ e.reverse)) := by
    intro x vx
    have lx := fuseValid_length vx
    rw [← sumOver_mul_left]
    refine sumOver_congr A.dim U fun u vu => ?_
    have lu := fuseValid_length vu
    have lxu : (x ++ u).length = (Q ++ U).length := by simp [lx,lu]
    have inner : ∀ y, Valid A.dim P y →
        ((if w = ((x ++ u) ++ y).take Q.length then (1 : K) else 0) *
          (F mid ((((x ++ u) ++ y).drop Q.length).take U.length) *
            (if e = (((x ++ u) ++ y).drop Q.length).drop U.length then 1 else 0))) *
        sumOver A.dim Q (fun z => G (((x ++ u) ++ y).take (Q ++ U).length) (i ++ z) *
          (if ((x ++ u) ++ y).drop (Q ++ U).length = z.reverse then 1 else 0)) =
        (if e = y then 1 else 0) * ((if w = x then 1 else 0) * (F mid u * G (x ++ u) (i ++ y.reverse))) := by
      intro y vy
      have e1 : ((x ++ u) ++ y).take Q.length = x := by rw [List.append_assoc,List.take_left' lx]
      have e2 : ((x ++ u) ++ y).drop Q.length = u ++ y := by rw [List.append_assoc,List.drop_left' lx]
      rw [e1,e2,List.take_left' lu,List.drop_left' lu,List.take_left' lxu,List.drop_left' lxu]
      have vyr : Valid A.dim Q y.reverse := by
        have := valid_dualWord_reverse vy
        rwa [← dQ,dualWord_dualWord] at this
      have hz : sumOver A.dim Q (fun z => G (x ++ u) (i ++ z) * (if y = z.reverse then 1 else 0)) =
          G (x ++ u) (i ++ y.reverse) := by
        calc sumOver A.dim Q (fun z => G (x ++ u) (i ++ z) * (if y = z.reverse then 1 else 0))
            = sumOver A.dim Q (fun z => G (x ++ u) (i ++ z) * (if z = y.reverse then 1 else 0)) :=
              sumOver_congr A.dim Q fun z _ => by
                by_cases h : z = y.reverse
                · subst h; simp
                · have h' : ¬y = z.reverse := fun h'' => h (by rw [h'',List.reverse_reverse])
                  simp [h,h']
          _ = G (x ++ u) (i ++ y.reverse) := sumOver_delta_right A.dim Q y.reverse vyr _
      rw [hz]
      ring
    rw [sumOver_congr A.dim P inner,MagicBlocks.sumOver_delta A.dim P e ve]
  rw [sumOver_congr A.dim Q step,MagicBlocks.sumOver_delta A.dim Q w vw]

/-- The fourth layer of the snake: the cap of `P` beside the identities of `R` and `P`. -/
theorem snake_layer₄ {Q P R : Word} (dQ : Q = WordNode.dualWord P) (H : List ℕ → K) (r p : List ℕ)
    (vr : Valid A.dim R r) (vp : Valid A.dim P p) :
    sumOver A.dim (Q ++ ((P ++ R) ++ P)) (fun m =>
        ((if (m.take (WordNode.dualWord P ++ P).length).drop P.length =
            ((m.take (WordNode.dualWord P ++ P).length).take P.length).reverse then 1 else 0) *
          ((if r = (m.drop (WordNode.dualWord P ++ P).length).take R.length then 1 else 0) *
            (if p = (m.drop (WordNode.dualWord P ++ P).length).drop R.length then 1 else 0))) * H m) =
      sumOver A.dim Q (fun w => H (w ++ ((w.reverse ++ r) ++ p))) := by
  have lPd : (WordNode.dualWord P).length = P.length := by simp [WordNode.dualWord]
  rw [sumOver_append_words]
  refine sumOver_congr A.dim Q fun w vw => ?_
  have lw : w.length = P.length := by rw [fuseValid_length vw,dQ,lPd]
  have vwr : Valid A.dim P w.reverse := by
    have := valid_dualWord_reverse vw
    rwa [dQ,dualWord_dualWord] at this
  rw [sumOver_append_words,sumOver_append_words]
  have point : ∀ p', Valid A.dim P p' → ∀ r', Valid A.dim R r' → ∀ y, Valid A.dim P y →
      ((if ((w ++ ((p' ++ r') ++ y)).take (WordNode.dualWord P ++ P).length).drop P.length =
          (((w ++ ((p' ++ r') ++ y)).take (WordNode.dualWord P ++ P).length).take P.length).reverse then (1 : K)
          else 0) *
        ((if r = ((w ++ ((p' ++ r') ++ y)).drop (WordNode.dualWord P ++ P).length).take R.length then 1 else 0) *
          (if p = ((w ++ ((p' ++ r') ++ y)).drop (WordNode.dualWord P ++ P).length).drop R.length then 1
            else 0))) * H (w ++ ((p' ++ r') ++ y)) =
      (if w.reverse = p' then 1 else 0) * ((if r = r' then 1 else 0) * ((if p = y then 1 else 0) *
        H (w ++ ((p' ++ r') ++ y)))) := by
    intro p' vp' r' vr' y _
    have lp' := fuseValid_length vp'
    have lr' := fuseValid_length vr'
    have split : w ++ ((p' ++ r') ++ y) = (w ++ p') ++ (r' ++ y) := by simp [List.append_assoc]
    have lwp : (w ++ p').length = (WordNode.dualWord P ++ P).length := by simp [lw,lp',lPd]
    rw [split,List.take_left' lwp,List.drop_left' lwp,List.drop_left' lw,List.take_left' lw,List.take_left' lr',
      List.drop_left' lr']
    by_cases a1 : w.reverse = p'
    · subst a1; simp
    · have a1' : ¬p' = w.reverse := fun h => a1 h.symm
      simp [a1,a1']
  calc sumOver A.dim P (fun p' => sumOver A.dim R (fun r' => sumOver A.dim P (fun y =>
        ((if ((w ++ ((p' ++ r') ++ y)).take (WordNode.dualWord P ++ P).length).drop P.length =
            (((w ++ ((p' ++ r') ++ y)).take (WordNode.dualWord P ++ P).length).take P.length).reverse then (1 : K)
            else 0) *
          ((if r = ((w ++ ((p' ++ r') ++ y)).drop (WordNode.dualWord P ++ P).length).take R.length then 1 else 0) *
            (if p = ((w ++ ((p' ++ r') ++ y)).drop (WordNode.dualWord P ++ P).length).drop R.length then 1
              else 0))) * H (w ++ ((p' ++ r') ++ y)))))
      = sumOver A.dim P (fun p' => (if w.reverse = p' then 1 else 0) * sumOver A.dim R (fun r' =>
          (if r = r' then 1 else 0) * sumOver A.dim P (fun y => (if p = y then 1 else 0) *
            H (w ++ ((p' ++ r') ++ y))))) := by
        refine sumOver_congr A.dim P fun p' vp' => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr A.dim R fun r' vr' => ?_
        rw [← sumOver_mul_left,← sumOver_mul_left]
        exact sumOver_congr A.dim P fun y vy => point p' vp' r' vr' y vy
    _ = sumOver A.dim P (fun p' => (if w.reverse = p' then 1 else 0) * H (w ++ ((p' ++ r) ++ p))) := by
        refine sumOver_congr A.dim P fun p' _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | congr 1
        rw [sumOver_congr A.dim R (g := fun r' => (if r = r' then (1 : K) else 0) * H (w ++ ((p' ++ r') ++ p)))
          fun r' _ => by rw [MagicBlocks.sumOver_delta A.dim P p vp]]
        exact MagicBlocks.sumOver_delta A.dim R r vr (fun r' => H (w ++ ((p' ++ r') ++ p)))
    _ = H (w ++ ((w.reverse ++ r) ++ p)) := MagicBlocks.sumOver_delta A.dim P w.reverse vwr _

/-- **The rotation of a map past its input** (Section 14): for `J : U → P R` and `T : U' Pᵛ → Pᵛ U` the snake
is a map `U' → R P` reading `J'(r p, u') = Σ_(z, u) T(z u, u' pᵛ) J(zᵛ r, u)`. -/
theorem den_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} {U : Word} {F G : List ℕ → List ℕ → K}
    (empty : ws.word e₀ = []) (dual : ws.word a' = WordNode.dualWord (ws.word a))
    (hJ : J.Den A ws U (ws.word a ++ rs.flatMap ws.word) F)
    (hT : T.Den A ws (us.flatMap ws.word ++ ws.word a') (ws.word a' ++ U) G) :
    (rotPastE e₀ a a' us rs T J).Den A ws (us.flatMap ws.word) (rs.flatMap ws.word ++ ws.word a)
      (fun o i => sumOver A.dim (ws.word a') (fun z => sumOver A.dim U (fun u =>
        G (z ++ u) (i ++ (o.drop (rs.flatMap ws.word).length).reverse) *
          F (z.reverse ++ o.take (rs.flatMap ws.word).length) u))) := by
  have dQ : WordNode.dualWord (ws.word a') = ws.word a := by rw [dual,dualWord_dualWord]
  have D1 := (Expr.den_tensor (den_idsE (A := A) empty us) (Expr.den_cup (A := A) (ws := ws) a')).cast
    (List.append_nil _) (show us.flatMap ws.word ++ (ws.word a' ++ WordNode.dualWord (ws.word a')) =
      (us.flatMap ws.word ++ ws.word a') ++ ws.word a by rw [dQ,List.append_assoc])
  have D2 := Expr.den_tensor hT (Expr.den_identity (A := A) (ws := ws) a)
  have D3 := (Expr.den_tensor (Expr.den_identity (A := A) (ws := ws) a')
    (Expr.den_tensor hJ (Expr.den_identity (A := A) (ws := ws) a))).cast
    (show ws.word a' ++ (U ++ ws.word a) = (ws.word a' ++ U) ++ ws.word a by rw [List.append_assoc]) rfl
  have D4 := (Expr.den_tensor (Expr.den_cap (A := A) (ws := ws) a)
    (Expr.den_tensor (den_idsE (A := A) empty rs) (Expr.den_identity (A := A) (ws := ws) a))).cast
    (show (WordNode.dualWord (ws.word a) ++ ws.word a) ++ (rs.flatMap ws.word ++ ws.word a) =
      ws.word a' ++ ((ws.word a ++ rs.flatMap ws.word) ++ ws.word a) by rw [dual]; simp [List.append_assoc])
    (List.nil_append _)
  have D12 := (Expr.den_comp D1 D2).congr (G' := fun m i => sumOver A.dim (ws.word a') (fun z =>
      G (m.take (ws.word a' ++ U).length) (i ++ z) * (if m.drop (ws.word a' ++ U).length = z.reverse then 1 else 0)))
    (fun m i _ vi => by
      rw [snake_layer₁ (U' := us.flatMap ws.word) (Q := ws.word a') (P := ws.word a) dQ _ i vi]
      exact sumOver_congr A.dim _ fun z vz =>
        snake_layer₂ (U' := us.flatMap ws.word) G m i z (fuseValid_length vi) (fuseValid_length vz))
  have D123 := (Expr.den_comp D12 D3).congr (G' := fun m i => sumOver A.dim U (fun u =>
      F ((m.drop (ws.word a').length).take (ws.word a ++ rs.flatMap ws.word).length) u *
        G (m.take (ws.word a').length ++ u)
          (i ++ ((m.drop (ws.word a').length).drop (ws.word a ++ rs.flatMap ws.word).length).reverse)))
    (fun m i vm _ => snake_layer₃ dQ F G _ _ _ i vm.take_append vm.drop_append.drop_append)
  refine (Expr.den_comp D123 D4).congr fun o i vo vi => ?_
  simp only [List.length_nil,List.drop_zero]
  rw [snake_layer₄ dual _ (o.take (rs.flatMap ws.word).length) (o.drop (rs.flatMap ws.word).length)
    vo.take_append vo.drop_append]
  refine sumOver_congr A.dim _ fun z vz => ?_
  have lz : z.length = (ws.word a').length := fuseValid_length vz
  have lzr : (z.reverse ++ o.take (rs.flatMap ws.word).length).length = (ws.word a ++ rs.flatMap ws.word).length := by
    have lo := fuseValid_length vo
    simp only [List.length_append,List.length_reverse,List.length_take,List.length_flatMap] at lo ⊢
    rw [lz,dual]
    simp [WordNode.dualWord]
    omega
  simp only [List.drop_left' lz,List.take_left' lz]
  rw [List.take_left' lzr,List.drop_left' lzr]
  exact sumOver_congr A.dim U fun u _ => mul_comm _ _

/-- **A cap at a position of the output** of a map: the genuine cap of the word at `a'` closes the two output words
`Pᵛ'ᵛ Pᵛ'` (`Pᵛ'` the word at `a'`) between the words at `ls` and at `rs`. -/
def capAtE (e₀ a' : ℕ) (ls rs : List ℕ) (J : Expr) : Expr :=
  .comp J (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs)))

/-- Capping reads addresses below `n` when its parts do. -/
theorem capAtE_within {e₀ a' n : ℕ} {ls rs : List ℕ} {J : Expr} (h₀ : e₀ < n) (ha' : a' < n)
    (hls : ∀ x ∈ ls, x < n) (hrs : ∀ x ∈ rs, x < n) (hJ : J.Within n) : (capAtE e₀ a' ls rs J).Within n :=
  ⟨hJ,⟨idsE_within h₀ ls hls,⟨ha',idsE_within h₀ rs hrs⟩⟩⟩

/-- The cap layer summed against a map: the two capped words read `x` and its reverse. -/
theorem capAt_layer {L P R : Word} (H : List ℕ → K) (o : List ℕ) (vo : Valid A.dim (L ++ R) o) :
    sumOver A.dim (L ++ ((WordNode.dualWord P ++ P) ++ R)) (fun m =>
        ((if o.take L.length = m.take L.length then 1 else 0) *
          ((if ((m.drop L.length).take (WordNode.dualWord P ++ P).length).drop P.length =
              (((m.drop L.length).take (WordNode.dualWord P ++ P).length).take P.length).reverse then 1 else 0) *
            (if o.drop L.length = (m.drop L.length).drop (WordNode.dualWord P ++ P).length then 1 else 0))) *
        H m) =
      sumOver A.dim (WordNode.dualWord P) (fun x => H (o.take L.length ++ ((x ++ x.reverse) ++ o.drop L.length))) := by
  have lPd : (WordNode.dualWord P).length = P.length := by simp [WordNode.dualWord]
  have vl := vo.take_append
  have vr := vo.drop_append
  rw [sumOver_append_words]
  calc sumOver A.dim L (fun l => sumOver A.dim ((WordNode.dualWord P ++ P) ++ R) (fun t =>
        ((if o.take L.length = (l ++ t).take L.length then 1 else 0) *
          ((if (((l ++ t).drop L.length).take (WordNode.dualWord P ++ P).length).drop P.length =
              ((((l ++ t).drop L.length).take (WordNode.dualWord P ++ P).length).take P.length).reverse then 1
              else 0) *
            (if o.drop L.length = ((l ++ t).drop L.length).drop (WordNode.dualWord P ++ P).length then 1 else 0))) *
        H (l ++ t)))
      = sumOver A.dim L (fun l => (if o.take L.length = l then 1 else 0) *
          sumOver A.dim (WordNode.dualWord P) (fun x => H (l ++ ((x ++ x.reverse) ++ o.drop L.length)))) := by
        refine sumOver_congr A.dim L fun l vl' => ?_
        have ll := fuseValid_length vl'
        rw [← sumOver_mul_left,sumOver_append_words,sumOver_append_words]
        refine sumOver_congr A.dim _ fun x vx => ?_
        have lx := fuseValid_length vx
        have vxr : Valid A.dim P x.reverse := by
          have := valid_dualWord_reverse vx
          rwa [dualWord_dualWord] at this
        have point : ∀ y, Valid A.dim P y → ∀ r, Valid A.dim R r →
            ((if o.take L.length = (l ++ ((x ++ y) ++ r)).take L.length then (1 : K) else 0) *
              ((if (((l ++ ((x ++ y) ++ r)).drop L.length).take (WordNode.dualWord P ++ P).length).drop P.length =
                  ((((l ++ ((x ++ y) ++ r)).drop L.length).take
                    (WordNode.dualWord P ++ P).length).take P.length).reverse then 1 else 0) *
                (if o.drop L.length = ((l ++ ((x ++ y) ++ r)).drop L.length).drop
                  (WordNode.dualWord P ++ P).length then 1 else 0))) * H (l ++ ((x ++ y) ++ r)) =
            (if x.reverse = y then 1 else 0) * ((if o.drop L.length = r then 1 else 0) *
              ((if o.take L.length = l then 1 else 0) * H (l ++ ((x ++ y) ++ r)))) := by
          intro y vy r _
          have ly := fuseValid_length vy
          have lxy : (x ++ y).length = (WordNode.dualWord P ++ P).length := by simp [lx,ly]
          rw [List.take_left' ll,List.drop_left' ll,List.take_left' lxy,List.drop_left' lxy,
            List.drop_left' (lx.trans lPd),List.take_left' (lx.trans lPd)]
          by_cases a1 : x.reverse = y
          · subst a1
            rw [ite_eq_left (rfl : x.reverse = x.reverse)]
            ring
          · have a1' : ¬y = x.reverse := fun h => a1 h.symm
            simp [a1,a1']
        calc sumOver A.dim P (fun y => sumOver A.dim R (fun r =>
              ((if o.take L.length = (l ++ ((x ++ y) ++ r)).take L.length then (1 : K) else 0) *
                ((if (((l ++ ((x ++ y) ++ r)).drop L.length).take (WordNode.dualWord P ++ P).length).drop P.length =
                    ((((l ++ ((x ++ y) ++ r)).drop L.length).take
                      (WordNode.dualWord P ++ P).length).take P.length).reverse then 1 else 0) *
                  (if o.drop L.length = ((l ++ ((x ++ y) ++ r)).drop L.length).drop
                    (WordNode.dualWord P ++ P).length then 1 else 0))) * H (l ++ ((x ++ y) ++ r))))
            = sumOver A.dim P (fun y => (if x.reverse = y then 1 else 0) * sumOver A.dim R (fun r =>
                (if o.drop L.length = r then 1 else 0) *
                  ((if o.take L.length = l then 1 else 0) * H (l ++ ((x ++ y) ++ r))))) := by
              refine sumOver_congr A.dim P fun y vy => ?_
              rw [← sumOver_mul_left]
              exact sumOver_congr A.dim R fun r vr' => point y vy r vr'
          _ = (if o.take L.length = l then 1 else 0) * H (l ++ ((x ++ x.reverse) ++ o.drop L.length)) := by
              rw [MagicBlocks.sumOver_delta A.dim P x.reverse vxr (fun y => sumOver A.dim R (fun r =>
                (if o.drop L.length = r then (1 : K) else 0) *
                  ((if o.take L.length = l then 1 else 0) * H (l ++ ((x ++ y) ++ r)))))]
              exact MagicBlocks.sumOver_delta A.dim R (o.drop L.length) vr _
    _ = sumOver A.dim (WordNode.dualWord P) (fun x => H (o.take L.length ++ ((x ++ x.reverse) ++ o.drop L.length))) :=
        MagicBlocks.sumOver_delta A.dim L (o.take L.length) vl _

/-- **The cap at a position of the output** (Section 14: a genuine cap joining two adjacent occurrences `X`, `Xᵛ`):
for `J: U → L (Pᵛ'ᵛ Pᵛ') R` the cap reads `J'(l r, i) = Σ_x J(l x xᵛ r, i)`. -/
theorem den_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} {U : Word} {F : List ℕ → List ℕ → K}
    (empty : ws.word e₀ = [])
    (hJ : J.Den A ws U (ls.flatMap ws.word ++ ((WordNode.dualWord (ws.word a') ++ ws.word a') ++ rs.flatMap ws.word))
      F) :
    (capAtE e₀ a' ls rs J).Den A ws U (ls.flatMap ws.word ++ rs.flatMap ws.word)
      (fun o i => sumOver A.dim (WordNode.dualWord (ws.word a')) (fun x =>
        F (o.take (ls.flatMap ws.word).length ++ ((x ++ x.reverse) ++ o.drop (ls.flatMap ws.word).length)) i)) := by
  have D := (Expr.den_tensor (den_idsE (A := A) empty ls)
    (Expr.den_tensor (Expr.den_cap (A := A) (ws := ws) a') (den_idsE (A := A) empty rs))).cast rfl
    (show ls.flatMap ws.word ++ ([] ++ rs.flatMap ws.word) = ls.flatMap ws.word ++ rs.flatMap ws.word by simp)
  refine (Expr.den_comp hJ D).congr fun o i vo _ => ?_
  simp only [List.length_nil,List.drop_zero]
  exact capAt_layer (fun m => F m i) o vo

end Snake

section SnakeNatural

variable {K : Type} [CommRing K] [StarRing K] {A : Alphabet K} {ws : WordProgram} {ps : List (ℕ × Blocks K)}

/-- **The rotation past the input is natural** when `J` and `T` are, for passages with mates on the letters of `P`. -/
theorem ndn_rotPastE {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) {e₀ a a' : ℕ}
    {us rs : List ℕ} {T J : Expr} {U : Word} {F G : List ℕ → List ℕ → K}
    (empty : ws.word e₀ = []) (dual : ws.word a' = WordNode.dualWord (ws.word a))
    (oldP : MagicBlocks.OnWord letters (ws.word a)) (oldQ : MagicBlocks.OnWord letters (ws.word a'))
    (hJ : J.NDen A ws ps U (ws.word a ++ rs.flatMap ws.word) F)
    (hT : T.NDen A ws ps (us.flatMap ws.word ++ ws.word a') (ws.word a' ++ U) G) :
    (rotPastE e₀ a a' us rs T J).NDen A ws ps (us.flatMap ws.word) (rs.flatMap ws.word ++ ws.word a)
      (fun o i => sumOver A.dim (ws.word a') (fun z => sumOver A.dim U (fun u =>
        G (z ++ u) (i ++ (o.drop (rs.flatMap ws.word).length).reverse) *
          F (z.reverse ++ o.take (rs.flatMap ws.word).length) u))) := by
  have dQ : WordNode.dualWord (ws.word a') = ws.word a := by rw [dual,dualWord_dualWord]
  have N1 := (Expr.ndn_tensor (ndn_idsE (A := A) (ps := ps) empty us) (ndn_cup pm a' oldQ)).cast
    (List.append_nil _) (show us.flatMap ws.word ++ (ws.word a' ++ WordNode.dualWord (ws.word a')) =
      (us.flatMap ws.word ++ ws.word a') ++ ws.word a by rw [dQ,List.append_assoc])
  have N2 := Expr.ndn_tensor hT (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) a)
  have N3 := (Expr.ndn_tensor (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) a')
    (Expr.ndn_tensor hJ (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) a))).cast
    (show ws.word a' ++ (U ++ ws.word a) = (ws.word a' ++ U) ++ ws.word a by rw [List.append_assoc]) rfl
  have N4 := (Expr.ndn_tensor (ndn_cap pm a oldP)
    (Expr.ndn_tensor (ndn_idsE (A := A) (ps := ps) empty rs) (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) a))).cast
    (show (WordNode.dualWord (ws.word a) ++ ws.word a) ++ (rs.flatMap ws.word ++ ws.word a) =
      ws.word a' ++ ((ws.word a ++ rs.flatMap ws.word) ++ ws.word a) by rw [dual]; simp [List.append_assoc])
    (List.nil_append _)
  exact (den_rotPastE empty dual hJ.1 hT.1).ndn (Expr.ndn_comp (Expr.ndn_comp (Expr.ndn_comp N1 N2) N3) N4)

/-- **The cap at a position is natural** when the map is, for passages with mates on the letters of the capped word. -/
theorem ndn_capAtE {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) {e₀ a' : ℕ} {ls rs : List ℕ}
    {J : Expr} {U : Word} {F : List ℕ → List ℕ → K} (empty : ws.word e₀ = [])
    (old : MagicBlocks.OnWord letters (ws.word a'))
    (hJ : J.NDen A ws ps U
      (ls.flatMap ws.word ++ ((WordNode.dualWord (ws.word a') ++ ws.word a') ++ rs.flatMap ws.word)) F) :
    (capAtE e₀ a' ls rs J).NDen A ws ps U (ls.flatMap ws.word ++ rs.flatMap ws.word)
      (fun o i => sumOver A.dim (WordNode.dualWord (ws.word a')) (fun x =>
        F (o.take (ls.flatMap ws.word).length ++ ((x ++ x.reverse) ++ o.drop (ls.flatMap ws.word).length)) i)) := by
  have N := (Expr.ndn_tensor (ndn_idsE (A := A) (ps := ps) empty ls)
    (Expr.ndn_tensor (ndn_cap pm a' old) (ndn_idsE (A := A) (ps := ps) empty rs))).cast rfl
    (show ls.flatMap ws.word ++ ([] ++ rs.flatMap ws.word) = ls.flatMap ws.word ++ rs.flatMap ws.word by simp)
  exact (den_capAtE empty hJ.1).ndn (Expr.ndn_comp hJ N)

end SnakeNatural

end SymPlGH.Record.Direct
