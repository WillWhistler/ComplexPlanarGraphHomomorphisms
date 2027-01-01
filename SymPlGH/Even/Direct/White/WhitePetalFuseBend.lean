module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSnake

/-!
# Bent states and bent maps

See Section 14. A coupon of the table typed as a state, a map `I → O`
read by its inputs as stored followed by its outputs (the product adjoints of Section 14), is read as a map by the plane
bend of its first block: a state `β` of `S₁ O` becomes a map from `I = S₁ᵛ` to `O`, the identity of `I` beside `β`,
then the genuine cap of `S₁` (`bendE`). It reads `β` at the reversed input followed by the output (`den_bendE`), and it
is natural when `β` is (`ndn_bendE`).

A map has its last input letter `y` bent to the end of its output by the genuine cup of `y` (`bendInE`), and its first
output letter bent to the front of its input by the genuine cap (`bendOutE`); both read the map at the moved index
(`den_bendInE`, `den_bendOutE`) and are natural when the map is (`ndn_bendInE`, `ndn_bendOutE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Bend

variable {K : Type} [CommRing K] {A : Alphabet K} {ws : WordProgram}

/-- **A state bent into a map**: the state `β` of `S₁ O` (`S₁` at `s₁`, `O` at `os`) read as a map from `I` (at `is`,
the dual of `S₁`) to `O`. -/
def bendE (e₀ s₁ : ℕ) (is os : List ℕ) (β : Expr) : Expr :=
  .comp (.tensor (idsE e₀ is) β) (.tensor (.cap s₁) (idsE e₀ os))

/-- The bent map reads addresses below `n` when its parts do. -/
theorem bendE_within {e₀ s₁ n : ℕ} {is os : List ℕ} {β : Expr} (h₀ : e₀ < n) (hs : s₁ < n)
    (his : ∀ x ∈ is, x < n) (hos : ∀ x ∈ os, x < n) (hβ : β.Within n) : (bendE e₀ s₁ is os β).Within n :=
  ⟨⟨idsE_within h₀ is his,hβ⟩,⟨hs,idsE_within h₀ os hos⟩⟩

/-- The sum of the bend: the cap reads the reversed input. -/
theorem bend_layer {I S O : Word} (hI : I = WordNode.dualWord S) (F : List ℕ → K) (o i : List ℕ)
    (vo : Valid A.dim O o) (vi : Valid A.dim I i) :
    sumOver A.dim (I ++ (S ++ O)) (fun m =>
        ((if (m.take (WordNode.dualWord S ++ S).length).drop S.length =
            ((m.take (WordNode.dualWord S ++ S).length).take S.length).reverse then 1 else 0) *
          (if o = m.drop (WordNode.dualWord S ++ S).length then 1 else 0)) *
        ((if m.take I.length = i then 1 else 0) * F (m.drop I.length))) =
      F (i.reverse ++ o) := by
  have lSd : (WordNode.dualWord S).length = S.length := by simp [WordNode.dualWord]
  have li := fuseValid_length vi
  have vir : Valid A.dim S i.reverse := by
    have := valid_dualWord_reverse vi
    rwa [hI,dualWord_dualWord] at this
  rw [sumOver_append_words]
  calc sumOver A.dim I (fun y => sumOver A.dim (S ++ O) (fun t =>
        ((if ((y ++ t).take (WordNode.dualWord S ++ S).length).drop S.length =
            (((y ++ t).take (WordNode.dualWord S ++ S).length).take S.length).reverse then 1 else 0) *
          (if o = (y ++ t).drop (WordNode.dualWord S ++ S).length then 1 else 0)) *
        ((if (y ++ t).take I.length = i then 1 else 0) * F ((y ++ t).drop I.length))))
      = sumOver A.dim I (fun y => (if i = y then 1 else 0) * F (y.reverse ++ o)) := by
        refine sumOver_congr A.dim I fun y vy => ?_
        have ly := fuseValid_length vy
        have lyS : y.length = S.length := by rw [ly,hI,lSd]
        rw [sumOver_append_words]
        have vyr : Valid A.dim S y.reverse := by
          have := valid_dualWord_reverse vy
          rwa [hI,dualWord_dualWord] at this
        have point : ∀ s, Valid A.dim S s → ∀ o', Valid A.dim O o' →
            ((if ((y ++ (s ++ o')).take (WordNode.dualWord S ++ S).length).drop S.length =
                (((y ++ (s ++ o')).take (WordNode.dualWord S ++ S).length).take S.length).reverse then (1 : K)
                else 0) *
              (if o = (y ++ (s ++ o')).drop (WordNode.dualWord S ++ S).length then 1 else 0)) *
            ((if (y ++ (s ++ o')).take I.length = i then 1 else 0) * F ((y ++ (s ++ o')).drop I.length)) =
            (if y.reverse = s then 1 else 0) * ((if o = o' then 1 else 0) *
              ((if i = y then 1 else 0) * F (s ++ o'))) := by
          intro s vs o' _
          have ls := fuseValid_length vs
          have lys : (y ++ s).length = (WordNode.dualWord S ++ S).length := by simp [lyS,ls,lSd]
          rw [show y ++ (s ++ o') = (y ++ s) ++ o' by rw [List.append_assoc],List.take_left' lys,List.drop_left' lys,
            List.drop_left' lyS,List.take_left' lyS,List.append_assoc,List.take_left' ly,List.drop_left' ly]
          by_cases a1 : y.reverse = s
          · subst a1
            rw [ite_eq_left (rfl : y.reverse = y.reverse)]
            by_cases a2 : y = i
            · subst a2; simp
            · simp [a2,Ne.symm a2]
          · have a1' : ¬s = y.reverse := fun h => a1 h.symm
            simp [a1,a1']
        calc sumOver A.dim S (fun s => sumOver A.dim O (fun o' =>
              ((if ((y ++ (s ++ o')).take (WordNode.dualWord S ++ S).length).drop S.length =
                  (((y ++ (s ++ o')).take (WordNode.dualWord S ++ S).length).take S.length).reverse then (1 : K)
                  else 0) *
                (if o = (y ++ (s ++ o')).drop (WordNode.dualWord S ++ S).length then 1 else 0)) *
              ((if (y ++ (s ++ o')).take I.length = i then 1 else 0) * F ((y ++ (s ++ o')).drop I.length))))
            = sumOver A.dim S (fun s => (if y.reverse = s then 1 else 0) * sumOver A.dim O (fun o' =>
                (if o = o' then 1 else 0) * ((if i = y then 1 else 0) * F (s ++ o')))) := by
              refine sumOver_congr A.dim S fun s vs => ?_
              rw [← sumOver_mul_left]
              exact sumOver_congr A.dim O fun o' vo' => point s vs o' vo'
          _ = (if i = y then 1 else 0) * F (y.reverse ++ o) := by
              rw [MagicBlocks.sumOver_delta A.dim S y.reverse vyr (fun s => sumOver A.dim O (fun o' =>
                (if o = o' then (1 : K) else 0) * ((if i = y then 1 else 0) * F (s ++ o'))))]
              exact MagicBlocks.sumOver_delta A.dim O o vo _
    _ = F (i.reverse ++ o) := MagicBlocks.sumOver_delta A.dim I i vi _

/-- **A state bent into a map** reads the state at the reversed input followed by the output. -/
theorem den_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} {Fβ : List ℕ → List ℕ → K} (empty : ws.word e₀ = [])
    (hI : is.flatMap ws.word = WordNode.dualWord (ws.word s₁))
    (hβ : β.Den A ws [] (ws.word s₁ ++ os.flatMap ws.word) Fβ) :
    (bendE e₀ s₁ is os β).Den A ws (is.flatMap ws.word) (os.flatMap ws.word) (fun o i => Fβ (i.reverse ++ o) []) := by
  have D1 := (Expr.den_tensor (den_idsE (A := A) empty is) hβ).cast (List.append_nil _) rfl
  have D2 := (Expr.den_tensor (Expr.den_cap (A := A) (ws := ws) s₁) (den_idsE (A := A) empty os)).cast
    (show (WordNode.dualWord (ws.word s₁) ++ ws.word s₁) ++ os.flatMap ws.word =
      is.flatMap ws.word ++ (ws.word s₁ ++ os.flatMap ws.word) by rw [hI,List.append_assoc]) (List.nil_append _)
  refine (Expr.den_comp D1 D2).congr fun o i vo vi => ?_
  have li := fuseValid_length vi
  simp only [List.length_nil,List.drop_zero,List.take_of_length_le (le_of_eq li),
    List.drop_of_length_le (le_of_eq li)]
  exact bend_layer hI (fun m => Fβ m []) o i vo vi

/-- The two orientations of one letter have the same assignments. -/
theorem valid_flip_single {dim : ℕ → ℕ} {M : ℕ} {b b' : Bool} {l : List ℕ} (h : Valid dim [(M,b)] l) :
    Valid dim [(M,b')] l := by
  cases h with
  | cons h1 t => cases t; exact List.Forall₂.cons h1 List.Forall₂.nil

/-- **The last input letter of a map bent to the end of its output**: the map `g : U y → V` read as a map `U → V yᵛ`,
the genuine cup of `y` (at `c`) beside the identity of `U`, then `g` beside the identity of `yᵛ` (at `d`). -/
def bendInE (e₀ c d : ℕ) (us : List ℕ) (g : Expr) : Expr :=
  .comp (.tensor (idsE e₀ us) (.cup c)) (.tensor g (.identity d))

/-- The inward bent map reads addresses below `n` when its parts do. -/
theorem bendInE_within {e₀ c d n : ℕ} {us : List ℕ} {g : Expr} (h₀ : e₀ < n) (hc : c < n) (hd : d < n)
    (hus : ∀ x ∈ us, x < n) (hg : g.Within n) : (bendInE e₀ c d us g).Within n :=
  ⟨⟨idsE_within h₀ us hus,hc⟩,⟨hg,hd⟩⟩

/-- **The first output letter of a map bent to the front of its input**: the map `f : U → y V` read as a map
`yᵛ U → V`, `f` beside the identity of `yᵛ` (at `d`), then the genuine cap of `y` (at `c`) beside the identity of `V`. -/
def bendOutE (e₀ c d : ℕ) (vs : List ℕ) (f : Expr) : Expr :=
  .comp (.tensor (.identity d) f) (.tensor (.cap c) (idsE e₀ vs))

/-- The outward bent map reads addresses below `n` when its parts do. -/
theorem bendOutE_within {e₀ c d n : ℕ} {vs : List ℕ} {f : Expr} (h₀ : e₀ < n) (hc : c < n) (hd : d < n)
    (hvs : ∀ x ∈ vs, x < n) (hf : f.Within n) : (bendOutE e₀ c d vs f).Within n :=
  ⟨⟨hd,hf⟩,⟨hc,idsE_within h₀ vs hvs⟩⟩

/-- **A map with its last input letter bent** reads the map at the output without its last letter and the input
followed by that letter. -/
theorem den_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : Expr} {y : Letter} {V : Word} {G : List ℕ → List ℕ → K}
    (empty : ws.word e₀ = []) (hc : ws.word c = [y]) (hd : ws.word d = [(y.1,!y.2)])
    (hg : g.Den A ws (us.flatMap ws.word ++ [y]) V G) :
    (bendInE e₀ c d us g).Den A ws (us.flatMap ws.word) (V ++ [(y.1,!y.2)])
      (fun o i => G (o.take V.length) (i ++ o.drop V.length)) := by
  have dualY : WordNode.dualWord [y] = [(y.1,!y.2)] := by simp [WordNode.dualWord]
  have D1 := (Expr.den_tensor (den_idsE (A := A) empty us) (Expr.den_cup (A := A) (ws := ws) c)).cast
    (List.append_nil _) (show us.flatMap ws.word ++ (ws.word c ++ WordNode.dualWord (ws.word c)) =
      (us.flatMap ws.word ++ [y]) ++ [(y.1,!y.2)] by rw [hc,dualY,List.append_assoc])
  have D2 := (Expr.den_tensor hg (Expr.den_identity (A := A) (ws := ws) d)).cast (by rw [hd]) (by rw [hd])
  refine (Expr.den_comp D1 D2).congr fun o i vo vi => ?_
  have li := fuseValid_length vi
  have vo1 : Valid A.dim [(y.1,!y.2)] (o.drop V.length) := vo.drop_append
  have vo2 : Valid A.dim [y] (o.drop V.length) := by
    obtain ⟨M,b⟩ := y
    simpa using valid_flip_single (b' := b) vo1
  simp only [hc,List.length_singleton]
  rw [show (us.flatMap ws.word ++ [y]) ++ [(y.1,!y.2)] = us.flatMap ws.word ++ ([y] ++ [(y.1,!y.2)]) by simp,
    sumOver_append_words]
  have point : ∀ mu, Valid A.dim (us.flatMap ws.word) mu →
      sumOver A.dim ([y] ++ [(y.1,!y.2)]) (fun t =>
        G (o.take V.length) ((mu ++ t).take (us.flatMap ws.word ++ [y]).length) *
          (if o.drop V.length = (mu ++ t).drop (us.flatMap ws.word ++ [y]).length then 1 else 0) *
        ((if (mu ++ t).take (us.flatMap ws.word).length = i.take (us.flatMap ws.word).length then 1 else 0) *
          (if ((mu ++ t).drop (us.flatMap ws.word).length).drop 1 =
            (((mu ++ t).drop (us.flatMap ws.word).length).take 1).reverse then 1 else 0))) =
      (if i = mu then 1 else 0) * G (o.take V.length) (mu ++ o.drop V.length) := by
    intro mu vmu
    have lmu := fuseValid_length vmu
    rw [sumOver_append_words]
    have inner : ∀ t1, Valid A.dim [y] t1 → ∀ t2, Valid A.dim [(y.1,!y.2)] t2 →
        G (o.take V.length) ((mu ++ (t1 ++ t2)).take (us.flatMap ws.word ++ [y]).length) *
          (if o.drop V.length = (mu ++ (t1 ++ t2)).drop (us.flatMap ws.word ++ [y]).length then 1 else 0) *
        ((if (mu ++ (t1 ++ t2)).take (us.flatMap ws.word).length = i.take (us.flatMap ws.word).length then 1 else 0) *
          (if ((mu ++ (t1 ++ t2)).drop (us.flatMap ws.word).length).drop 1 =
            (((mu ++ (t1 ++ t2)).drop (us.flatMap ws.word).length).take 1).reverse then 1 else 0)) =
        (if o.drop V.length = t2 then 1 else 0) * ((if t2 = t1 then 1 else 0) *
          ((if i = mu then 1 else 0) * G (o.take V.length) (mu ++ t1))) := by
      intro t1 vt1 t2 vt2
      have l1 := fuseValid_length vt1
      have l2 := fuseValid_length vt2
      simp only [List.length_singleton] at l1 l2
      obtain ⟨k1,rfl⟩ := List.length_eq_one_iff.mp l1
      obtain ⟨k2,rfl⟩ := List.length_eq_one_iff.mp l2
      have lmu' : (us.flatMap ws.word ++ [y]).length = mu.length + 1 := by simp [lmu]
      rw [lmu',List.take_of_length_le (le_of_eq li),← lmu,List.take_left' rfl,List.drop_left' rfl]
      rw [show mu ++ ([k1] ++ [k2]) = (mu ++ [k1]) ++ [k2] by simp,List.take_left' (by simp),
        List.drop_left' (by simp)]
      by_cases e1 : i = mu
      · subst e1
        by_cases e2 : k2 = k1
        · subst e2; simp [mul_comm]
        · simp [e2]
      · have e1' : ¬mu = i := fun h => e1 h.symm
        simp [e1,e1']
    calc sumOver A.dim [y] (fun t1 => sumOver A.dim [(y.1,!y.2)] (fun t2 =>
          G (o.take V.length) ((mu ++ (t1 ++ t2)).take (us.flatMap ws.word ++ [y]).length) *
            (if o.drop V.length = (mu ++ (t1 ++ t2)).drop (us.flatMap ws.word ++ [y]).length then 1 else 0) *
          ((if (mu ++ (t1 ++ t2)).take (us.flatMap ws.word).length = i.take (us.flatMap ws.word).length then 1 else 0) *
            (if ((mu ++ (t1 ++ t2)).drop (us.flatMap ws.word).length).drop 1 =
              (((mu ++ (t1 ++ t2)).drop (us.flatMap ws.word).length).take 1).reverse then 1 else 0))))
        = sumOver A.dim [y] (fun t1 => (if o.drop V.length = t1 then 1 else 0) *
            ((if i = mu then 1 else 0) * G (o.take V.length) (mu ++ t1))) := by
          refine sumOver_congr A.dim [y] fun t1 vt1 => ?_
          rw [sumOver_congr A.dim [(y.1,!y.2)] fun t2 vt2 => inner t1 vt1 t2 vt2,
            MagicBlocks.sumOver_delta A.dim _ _ vo1]
      _ = _ := by
          rw [MagicBlocks.sumOver_delta A.dim _ _ vo2]
  rw [sumOver_congr A.dim _ point,MagicBlocks.sumOver_delta A.dim _ _ vi]

/-- **A map with its first output letter bent** reads the map at that letter, the first input index, followed by the
output, and the rest of the input. -/
theorem den_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} {y : Letter} {U : Word} {F : List ℕ → List ℕ → K}
    (empty : ws.word e₀ = []) (hc : ws.word c = [y]) (hd : ws.word d = [(y.1,!y.2)])
    (hf : f.Den A ws U ([y] ++ vs.flatMap ws.word) F) :
    (bendOutE e₀ c d vs f).Den A ws ([(y.1,!y.2)] ++ U) (vs.flatMap ws.word)
      (fun o i => F (i.take 1 ++ o) (i.drop 1)) := by
  have dualY : WordNode.dualWord [y] = [(y.1,!y.2)] := by simp [WordNode.dualWord]
  have D1 := (Expr.den_tensor (Expr.den_identity (A := A) (ws := ws) d) hf).cast (by rw [hd])
    (show ws.word d ++ ([y] ++ vs.flatMap ws.word) = ([(y.1,!y.2)] ++ [y]) ++ vs.flatMap ws.word by
      rw [hd,List.append_assoc])
  have D2 := (Expr.den_tensor (Expr.den_cap (A := A) (ws := ws) c) (den_idsE (A := A) empty vs)).cast
    (by rw [hc,dualY]) (List.nil_append _)
  refine (Expr.den_comp D1 D2).congr fun o i vo vi => ?_
  have li := fuseValid_length vi
  have vi1 : Valid A.dim [(y.1,!y.2)] (i.take 1) := vi.take_append
  have vi2 : Valid A.dim [y] (i.take 1) := by
    obtain ⟨M,b⟩ := y
    simpa using valid_flip_single (b' := b) vi1
  simp only [hd,hc,dualY,List.length_singleton,List.length_nil,List.drop_zero]
  rw [show ([(y.1,!y.2)] ++ [y]) ++ vs.flatMap ws.word = [(y.1,!y.2)] ++ ([y] ++ vs.flatMap ws.word) by simp,
    sumOver_append_words]
  have point : ∀ t0, Valid A.dim [(y.1,!y.2)] t0 →
      sumOver A.dim ([y] ++ vs.flatMap ws.word) (fun t =>
        (if ((t0 ++ t).take ([(y.1,!y.2)] ++ [y]).length).drop 1 =
            (((t0 ++ t).take ([(y.1,!y.2)] ++ [y]).length).take 1).reverse then 1 else 0) *
          (if o = (t0 ++ t).drop ([(y.1,!y.2)] ++ [y]).length then 1 else 0) *
        ((if (t0 ++ t).take 1 = i.take 1 then 1 else 0) * F ((t0 ++ t).drop 1) (i.drop 1))) =
      (if i.take 1 = t0 then 1 else 0) * F (t0 ++ o) (i.drop 1) := by
    intro t0 vt0
    have l0 := fuseValid_length vt0
    simp only [List.length_singleton] at l0
    obtain ⟨k0,rfl⟩ := List.length_eq_one_iff.mp l0
    rw [sumOver_append_words]
    have inner : ∀ t1, Valid A.dim [y] t1 → ∀ tv, Valid A.dim (vs.flatMap ws.word) tv →
        (if (([k0] ++ (t1 ++ tv)).take ([(y.1,!y.2)] ++ [y]).length).drop 1 =
            ((([k0] ++ (t1 ++ tv)).take ([(y.1,!y.2)] ++ [y]).length).take 1).reverse then 1 else 0) *
          (if o = ([k0] ++ (t1 ++ tv)).drop ([(y.1,!y.2)] ++ [y]).length then 1 else 0) *
        ((if ([k0] ++ (t1 ++ tv)).take 1 = i.take 1 then 1 else 0) * F (([k0] ++ (t1 ++ tv)).drop 1) (i.drop 1)) =
        (if o = tv then 1 else 0) * ((if [k0] = t1 then 1 else 0) *
          ((if i.take 1 = [k0] then 1 else 0) * F ([k0] ++ tv) (i.drop 1))) := by
      intro t1 vt1 tv _
      have l1 := fuseValid_length vt1
      simp only [List.length_singleton] at l1
      obtain ⟨k1,rfl⟩ := List.length_eq_one_iff.mp l1
      simp only [List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
        List.drop_zero]
      by_cases e1 : k1 = k0
      · subst e1
        by_cases e2 : i.take 1 = [k1]
        · rw [e2]; by_cases e3 : o = tv <;> simp [e3]
        · simp [e2,Ne.symm e2]
      · have e1' : ¬[k0] = [k1] := by simpa using Ne.symm e1
        simp [e1,e1']
    calc sumOver A.dim [y] (fun t1 => sumOver A.dim (vs.flatMap ws.word) (fun tv =>
          (if (([k0] ++ (t1 ++ tv)).take ([(y.1,!y.2)] ++ [y]).length).drop 1 =
              ((([k0] ++ (t1 ++ tv)).take ([(y.1,!y.2)] ++ [y]).length).take 1).reverse then 1 else 0) *
            (if o = ([k0] ++ (t1 ++ tv)).drop ([(y.1,!y.2)] ++ [y]).length then 1 else 0) *
          ((if ([k0] ++ (t1 ++ tv)).take 1 = i.take 1 then 1 else 0) * F (([k0] ++ (t1 ++ tv)).drop 1) (i.drop 1))))
        = sumOver A.dim [y] (fun t1 => (if [k0] = t1 then 1 else 0) *
            ((if i.take 1 = [k0] then 1 else 0) * F ([k0] ++ o) (i.drop 1))) := by
          refine sumOver_congr A.dim [y] fun t1 vt1 => ?_
          rw [sumOver_congr A.dim _ fun tv vtv => inner t1 vt1 tv vtv,MagicBlocks.sumOver_delta A.dim _ _ vo]
      _ = _ := by
          have vk0 : Valid A.dim [y] [k0] := by
            obtain ⟨M,b⟩ := y
            simpa using valid_flip_single (b' := b) vt0
          rw [MagicBlocks.sumOver_delta A.dim _ _ vk0]
  rw [sumOver_congr A.dim _ point,MagicBlocks.sumOver_delta A.dim _ _ vi1]

end Bend

section BendNatural

variable {K : Type} [CommRing K] [StarRing K] {A : Alphabet K} {ws : WordProgram} {ps : List (ℕ × Blocks K)}

/-- **A state bent into a map is natural** when the state is, for passages with mates on the letters of `S₁`. -/
theorem ndn_bendE {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) {e₀ s₁ : ℕ} {is os : List ℕ}
    {β : Expr} {Fβ : List ℕ → List ℕ → K} (empty : ws.word e₀ = [])
    (hI : is.flatMap ws.word = WordNode.dualWord (ws.word s₁)) (old : MagicBlocks.OnWord letters (ws.word s₁))
    (hβ : β.NDen A ws ps [] (ws.word s₁ ++ os.flatMap ws.word) Fβ) :
    (bendE e₀ s₁ is os β).NDen A ws ps (is.flatMap ws.word) (os.flatMap ws.word)
      (fun o i => Fβ (i.reverse ++ o) []) := by
  have N1 := (Expr.ndn_tensor (ndn_idsE (A := A) (ps := ps) empty is) hβ).cast (List.append_nil _) rfl
  have N2 := (Expr.ndn_tensor (ndn_cap pm s₁ old) (ndn_idsE (A := A) (ps := ps) empty os)).cast
    (show (WordNode.dualWord (ws.word s₁) ++ ws.word s₁) ++ os.flatMap ws.word =
      is.flatMap ws.word ++ (ws.word s₁ ++ os.flatMap ws.word) by rw [hI,List.append_assoc]) (List.nil_append _)
  exact (den_bendE empty hI hβ.1).ndn (Expr.ndn_comp N1 N2)

/-- **A map with its last input letter bent is natural** when the map is, for passages with mates on the letter. -/
theorem ndn_bendInE {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) {e₀ c d : ℕ} {us : List ℕ}
    {g : Expr} {y : Letter} {V : Word} {G : List ℕ → List ℕ → K} (empty : ws.word e₀ = []) (hc : ws.word c = [y])
    (hd : ws.word d = [(y.1,!y.2)]) (old : y.1 ∈ letters) (hg : g.NDen A ws ps (us.flatMap ws.word ++ [y]) V G) :
    (bendInE e₀ c d us g).NDen A ws ps (us.flatMap ws.word) (V ++ [(y.1,!y.2)])
      (fun o i => G (o.take V.length) (i ++ o.drop V.length)) := by
  have dualY : WordNode.dualWord [y] = [(y.1,!y.2)] := by simp [WordNode.dualWord]
  have oldC : MagicBlocks.OnWord letters (ws.word c) := by
    rw [hc]; intro a ha; rw [List.mem_singleton.mp ha]; exact old
  have N1 := (Expr.ndn_tensor (ndn_idsE (A := A) (ps := ps) empty us) (ndn_cup pm c oldC)).cast
    (List.append_nil _) (show us.flatMap ws.word ++ (ws.word c ++ WordNode.dualWord (ws.word c)) =
      (us.flatMap ws.word ++ [y]) ++ [(y.1,!y.2)] by rw [hc,dualY,List.append_assoc])
  have N2 := (Expr.ndn_tensor hg (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) d)).cast (by rw [hd]) (by rw [hd])
  exact (den_bendInE empty hc hd hg.1).ndn (Expr.ndn_comp N1 N2)

/-- **A map with its first output letter bent is natural** when the map is, for passages with mates on the letter. -/
theorem ndn_bendOutE {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) {e₀ c d : ℕ} {vs : List ℕ}
    {f : Expr} {y : Letter} {U : Word} {F : List ℕ → List ℕ → K} (empty : ws.word e₀ = []) (hc : ws.word c = [y])
    (hd : ws.word d = [(y.1,!y.2)]) (old : y.1 ∈ letters) (hf : f.NDen A ws ps U ([y] ++ vs.flatMap ws.word) F) :
    (bendOutE e₀ c d vs f).NDen A ws ps ([(y.1,!y.2)] ++ U) (vs.flatMap ws.word)
      (fun o i => F (i.take 1 ++ o) (i.drop 1)) := by
  have dualY : WordNode.dualWord [y] = [(y.1,!y.2)] := by simp [WordNode.dualWord]
  have oldC : MagicBlocks.OnWord letters (ws.word c) := by
    rw [hc]; intro a ha; rw [List.mem_singleton.mp ha]; exact old
  have N1 := (Expr.ndn_tensor (Expr.ndn_identity (A := A) (ws := ws) (ps := ps) d) hf).cast (by rw [hd])
    (show ws.word d ++ ([y] ++ vs.flatMap ws.word) = ([(y.1,!y.2)] ++ [y]) ++ vs.flatMap ws.word by
      rw [hd,List.append_assoc])
  have N2 := (Expr.ndn_tensor (ndn_cap pm c oldC) (ndn_idsE (A := A) (ps := ps) empty vs)).cast
    (by rw [hc,dualY]) (List.nil_append _)
  exact (den_bendOutE empty hc hd hf.1).ndn (Expr.ndn_comp N1 N2)

end BendNatural

end SymPlGH.Record.Direct
