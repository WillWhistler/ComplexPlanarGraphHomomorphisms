module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripNestRows
public import SymPlGH.Evaluation.Odd.Record.VisibleReach
public import SymPlGH.Evaluation.Odd.Record.LiftedStripRead

/-!
# The ends of the output of a word subdivision at the lifts

Sections 12 and 14 (the columns reached from the reading block), read in the labelled frame of Section 14.

The output selected word `fs ++ sC ++ ds.reverse` of a word subdivision at the left lift of its output starts with
the typed far selections and ends with the typed dual selections, read from the outside in at the left lifts of their
letters (`LiftedLetters.selWord_strip_take`, `LiftedLetters.selWord_strip_dual`). On these typed ends the agreement of
the far slot moved back by a slot permutation with the dual slot is the agreement of the untyped slots after the move
(`LiftedLetters.zip_typed_iff`). The block map of the dual letters carries a block reached at the lift of the output
to a block reached at the left lift of the reversed dual word, and back when the lines are total
(`LiftedLetters.reached_forcedBlock`, `LiftedLetters.reached_of_forcedBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace LiftedLetters

section Ends

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The selected word of a selection at a lift has the length of the selection. -/
theorem length_selWord : ∀ (tw : TSel readers) (l : H), (T.selWord readers hreaders tw l).length = tw.length
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      change (T.selWord readers hreaders rest (T.σ a * l)).length + 1 = rest.length + 1
      rw [length_selWord rest (T.σ a * l)]

/-- **The dual selections read from the inside out are the typed dual selections reversed**: the selected word of the
reversed dual selections at the left lift of the reversed dual word, read backwards. -/
theorem selWord_reverse_dualSelL : ∀ (ds : TSel readers) (ρ : H),
    (T.selWord readers hreaders ds.reverse (leftLift T.σ (TSel.letters ds).reverse ρ)).reverse =
      T.dualSelL readers hreaders ds ρ
  | [], _ => rfl
  | ⟨a, i⟩ :: ds, ρ => by
      have hl : leftLift T.σ (TSel.letters (⟨a, i⟩ :: ds)).reverse ρ =
          leftLift T.σ (TSel.letters ds).reverse (leftLift T.σ [a] ρ) := by
        rw [← leftLift_append]
        simp [TSel.letters]
      have e := T.selWord_append readers hreaders ds.reverse [⟨a, i⟩]
        (leftLift T.σ (TSel.letters ds).reverse (leftLift T.σ [a] ρ)) (leftLift T.σ [a] ρ)
        (by rw [TSel.letters, List.map_reverse, wordPerm_mul_leftLift])
      rw [hl, List.reverse_cons, e, List.reverse_append, selWord_reverse_dualSelL ds (leftLift T.σ [a] ρ)]
      rfl

/-- **The far selections of the output of a word subdivision**: its output selected word at the left lift of its
output begins with the far selections at that lift. -/
theorem selWord_strip_take (fs ds sC : TSel readers) (ρ : H) :
    (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
        (leftLift T.σ (fs.letters ++ (sC.letters ++ ds.letters.reverse)) ρ)).take fs.length =
      T.selWord readers hreaders fs (leftLift T.σ (fs.letters ++ (sC.letters ++ ds.letters.reverse)) ρ) := by
  rw [T.selWord_append readers hreaders fs (sC ++ ds.reverse) _
    (leftLift T.σ (sC.letters ++ ds.letters.reverse) ρ) (wordPerm_mul_leftLift_append T.σ _ _ ρ).symm,
    List.take_left' (T.length_selWord readers hreaders fs _)]

/-- **The dual selections of the output of a word subdivision**: its output selected word at the left lift of its
output, read backwards, begins with the typed dual selections from the outside in. -/
theorem selWord_strip_dual (fs ds sC : TSel readers) (ρ : H) :
    (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
        (leftLift T.σ (fs.letters ++ (sC.letters ++ ds.letters.reverse)) ρ)).reverse.take ds.length =
      T.dualSelL readers hreaders ds ρ := by
  have e1 := T.selWord_append readers hreaders fs (sC ++ ds.reverse)
    (leftLift T.σ (fs.letters ++ (sC.letters ++ ds.letters.reverse)) ρ)
    (leftLift T.σ (sC.letters ++ ds.letters.reverse) ρ) (wordPerm_mul_leftLift_append T.σ _ _ ρ).symm
  have e2 := T.selWord_append readers hreaders sC ds.reverse (leftLift T.σ (sC.letters ++ ds.letters.reverse) ρ)
    (leftLift T.σ (TSel.letters ds).reverse ρ) (wordPerm_mul_leftLift_append T.σ _ _ ρ).symm
  have hlen : (T.selWord readers hreaders ds.reverse (leftLift T.σ (TSel.letters ds).reverse ρ)).reverse.length =
      ds.length := by
    rw [List.length_reverse, T.length_selWord readers hreaders, List.length_reverse]
  rw [e1, e2, List.reverse_append, List.reverse_append, List.append_assoc, List.take_left' hlen,
    T.selWord_reverse_dualSelL readers hreaders ds ρ]

/-- **The diagonal on the typed ends is the diagonal on the untyped slots** (the equality of the readings of the far
and the dual letter): the far slot moved back by `g` on the sort of its typed letter agrees with the dual slot exactly
when the untyped slots of the far selections moved by `g` agree with those of the dual selections. -/
theorem zip_typed_iff (g : R.Perms) : ∀ (fs ds : TSel readers) (l ρ : H), fs.length = ds.length →
    ((∀ x ∈ List.zip (T.selWord readers hreaders fs l) (T.dualSelL readers hreaders ds ρ),
        ((R.readerAct g x.1.1) x.1.2).val = x.2.2.val) ↔
      ∀ x ∈ List.zip (T.moveSel readers hreaders g l fs) ds, x.1.2.val = x.2.2.val)
  | [], [], _, _, _ => by simp [selWord, dualSelL, moveSel]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | ⟨a, i⟩ :: fs, ⟨b, j⟩ :: ds, l, ρ, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih := zip_typed_iff g fs ds (T.σ a * l) (leftLift T.σ [b] ρ) h
      change ((∀ x ∈ List.zip (⟨T.lo l a, finCongr (hreaders l a).symm i⟩ ::
          T.selWord readers hreaders fs (T.σ a * l)) (⟨T.lo (leftLift T.σ [b] ρ) b,
            finCongr (hreaders (leftLift T.σ [b] ρ) b).symm j⟩ ::
          T.dualSelL readers hreaders ds (leftLift T.σ [b] ρ)), ((R.readerAct g x.1.1) x.1.2).val = x.2.2.val) ↔
        ∀ x ∈ List.zip (⟨a, finCongr (hreaders l a) (R.readerAct g (T.lo l a) (finCongr (hreaders l a).symm i))⟩ ::
          T.moveSel readers hreaders g (T.σ a * l) fs) (⟨b, j⟩ :: ds), x.1.2.val = x.2.2.val)
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih]
      simp

/-- **The output selected word of a word subdivision splits at its far word, the output of the child and its dual
word.** -/
theorem exists_strip_split (tv : TSel readers) (a b c : List (Fin n)) (h : tv.letters = a ++ (b ++ c.reverse)) :
    ∃ fs sC ds : TSel readers, tv = fs ++ (sC ++ ds.reverse) ∧ fs.letters = a ∧ sC.letters = b ∧ ds.letters = c := by
  refine ⟨tv.take a.length, (tv.drop a.length).take b.length, ((tv.drop a.length).drop b.length).reverse, ?_, ?_, ?_,
    ?_⟩
  · rw [List.reverse_reverse, List.take_append_drop, List.take_append_drop]
  · rw [TSel.letters, List.map_take, ← TSel.letters, h, List.take_left' rfl]
  · rw [TSel.letters, List.map_take, List.map_drop, ← TSel.letters, h, List.drop_left' rfl, List.take_left' rfl]
  · rw [TSel.letters, List.map_reverse, List.map_drop, List.map_drop, ← TSel.letters, h, List.drop_left' rfl,
      List.drop_left' rfl, List.reverse_reverse]

end Ends

section Reach

variable {laws : R.Laws} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The block map of the dual letters carries a reached block to a reached block** (Lemma 14.36:
the columns reached from
the reading block): a block reached at the lift of the output of a word subdivision, carried by its typed dual lines,
is reached at the left lift of the reversed dual word. -/
theorem reached_forcedBlock : ∀ (ds : TSel readers) (ρ : H) (c b : Fin M.blocks), T.Reached M ρ c →
    (∀ x ∈ T.dualSelL readers hreaders ds ρ, M.isLine x.1) →
    forcedBlock M (T.dualSelL readers hreaders ds ρ) c = some b →
    T.Reached M (leftLift T.σ (TSel.letters ds).reverse ρ) b
  | [], ρ, c, b, hc, _, hb => by
      obtain rfl : c = b := Option.some.inj hb
      simpa using hc
  | ⟨a, i⟩ :: ds, ρ, c, b, hc, hl, hb => by
      change ((M.leftOf [⟨T.lo (leftLift T.σ [a] ρ) a, finCongr (hreaders (leftLift T.σ [a] ρ) a).symm i⟩] c).bind
        (forcedBlock M (T.dualSelL readers hreaders ds (leftLift T.σ [a] ρ)))) = some b at hb
      rcases hc₁ : M.leftOf [⟨T.lo (leftLift T.σ [a] ρ) a, finCongr (hreaders (leftLift T.σ [a] ρ) a).symm i⟩] c
        with _ | c₁
      · rw [hc₁] at hb
        exact absurd hb (by simp)
      · rw [hc₁, Option.bind_some] at hb
        have hx : M.isLine (T.lo (leftLift T.σ [a] ρ) a) := hl _ (List.mem_cons_self ..)
        have hρ : T.σ a * leftLift T.σ [a] ρ = ρ := by simp [leftLift]
        have h₁ : T.Reached M (leftLift T.σ [a] ρ) c₁ := Reached.step a _ hx (by rw [hρ]; exact hc) hc₁
        have h₂ := reached_forcedBlock ds (leftLift T.σ [a] ρ) c₁ b h₁ (fun x hx' => hl x (List.mem_cons_of_mem _ hx'))
          hb
        have e : leftLift T.σ (TSel.letters (⟨a, i⟩ :: ds)).reverse ρ =
            leftLift T.σ (TSel.letters ds).reverse (leftLift T.σ [a] ρ) := by
          rw [← leftLift_append]
          simp [TSel.letters]
        rw [e]
        exact h₂

/-- **Back along the dual letters** (Sections 12 and 14: a step of a line letter is undone by a chain of
steps): when the line letters are total lines closed under the dual, a column whose block under the dual lines is
reached at the left lift of the reversed dual word is reached at the lift of the output. -/
theorem reached_of_forcedBlock {dual : Fin n → Fin n} (hL : T.TotalLines M dual) :
    ∀ (ds : TSel readers) (ρ : H) (c b : Fin M.blocks), T.Reached M (leftLift T.σ (TSel.letters ds).reverse ρ) b →
      (∀ x ∈ T.dualSelL readers hreaders ds ρ, M.isLine x.1) →
      forcedBlock M (T.dualSelL readers hreaders ds ρ) c = some b → T.Reached M ρ c
  | [], ρ, c, b, hb', _, hb => by
      obtain rfl : c = b := Option.some.inj hb
      simpa using hb'
  | ⟨a, i⟩ :: ds, ρ, c, b, hb', hl, hb => by
      change ((M.leftOf [⟨T.lo (leftLift T.σ [a] ρ) a, finCongr (hreaders (leftLift T.σ [a] ρ) a).symm i⟩] c).bind
        (forcedBlock M (T.dualSelL readers hreaders ds (leftLift T.σ [a] ρ)))) = some b at hb
      rcases hc₁ : M.leftOf [⟨T.lo (leftLift T.σ [a] ρ) a, finCongr (hreaders (leftLift T.σ [a] ρ) a).symm i⟩] c
        with _ | c₁
      · rw [hc₁] at hb
        exact absurd hb (by simp)
      · rw [hc₁, Option.bind_some] at hb
        have hx : M.isLine (T.lo (leftLift T.σ [a] ρ) a) := hl _ (List.mem_cons_self ..)
        have hρ : ρ = T.σ a * leftLift T.σ [a] ρ := by simp [leftLift]
        have e : leftLift T.σ (TSel.letters (⟨a, i⟩ :: ds)).reverse ρ =
            leftLift T.σ (TSel.letters ds).reverse (leftLift T.σ [a] ρ) := by
          rw [← leftLift_append]
          simp [TSel.letters]
        rw [e] at hb'
        have h₁ := reached_of_forcedBlock hL ds (leftLift T.σ [a] ρ) c₁ b hb'
          (fun x hx' => hl x (List.mem_cons_of_mem _ hx')) hb
        have hstep : T.lineStep M (ρ, c) (leftLift T.σ [a] ρ, c₁) := ⟨a, _, hx, hρ, hc₁⟩
        exact Reached.of_reflTransGen (hL.reach_of_lineStep hstep) h₁

end Reach

section Read

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H) (laws : R.Laws)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q))
  (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers)

/-- **(Section 14) on the read word subdivision at the lifts**: the probe row of the read gate of a word followed by the
identities of its outer words around the child, at an output selected word read from an input selected word and split
as `fs ++ sC ++ ds.reverse`, is nonzero exactly when the far slots moved back by the top label of the child agree with
the dual slots, and the probe row of the child at the list `1` and the forced block of the column under the typed dual
selections is nonzero; the gates satisfy the range condition at equal slots and kill the rows at different slots. The
readers are absorbed by the output selected word (`mrow_readStrip_eq_nest_of_sel`), and the nested form is read by
`mrow_nestStrip_ne_zero_iff`. -/
theorem mrow_readStrip_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (htot : ∀ (l : H) (b : Fin R₀.letters), M.isLine (T.lo l b) → ∀ (i : Fin (R.readerCount (T.lo l b)))
      (c : Fin M.blocks), ∃ b', M.leftOf [⟨T.lo l b, i⟩] c = some b')
    (good : Fin R₀.letters → List (Fin R₀.letters) → Prop)
    (hB : ∀ (ρ : H) (a : Fin R₀.letters) (Q : List (Fin R₀.letters)), good a Q →
      ∀ (ℓg : Expr.Labels R.Perms readers (gate a Q)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      ∀ (lin : H) (h : R.Perms) (s : H) (i : Fin (readers (far a))) (j : Fin (readers (dualL a))),
      (i.val = j.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩] (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0 →
        ∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q = 0) ∧
      (i.val ≠ j.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩] (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0))
    (W Q : List (Fin R₀.letters)) (hgood : GoodWord nextPort good W Q) {Y : List (Fin R₀.letters)}
    (eC : Expr R₀.signature (innerPort nextPort W Q) Y)
    (ρ ρC lin : H) (hρC : ρC = leftLift T.σ (W.map dualL).reverse ρ)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (readFold far dualL nextPort gate W Q)
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ)
    (h : R.Perms) (s : H) (tu : TSel readers) (htu : tu.letters = Q) (fs ds sC : TSel readers)
    (hfs : fs.letters = W.map far) (hds : ds.letters = W.map dualL) (hsC : sC.letters = Y)
    (htv : fs ++ (sC ++ ds.reverse) = T.outSelL readers hreaders couponOutL ρ
      (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ tu)
    (hl : ∀ x ∈ T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ), M.isLine x.1)
    (ev : (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).letters =
        T.word (W.map far ++ (Y ++ (W.map dualL).reverse)) (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ h s)
        (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
          (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)) ev c ≠ 0 ↔
      (∀ x ∈ List.zip (T.selWord readers hreaders fs (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
          (T.dualSelL readers hreaders ds ρ),
          (R.readerAct (Expr.top eC ℓ.2.2.2.2.2.1)⁻¹ x.1.1 x.1.2).val = x.2.2.val) ∧
      ∃ b, forcedBlock M (T.dualSelL readers hreaders ds ρ) c = some b ∧
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (innerPort nextPort W Q) ρC) ρC eC
          ℓ.2.2.2.2.2.1 1 1) (T.selWord readers hreaders sC (leftLift T.σ Y ρC))
          (T.letters_selWord readers hreaders sC _ hsC) b ≠ 0 := by
  have hlen : fs.length = ds.length := by
    have e1 := congrArg List.length hfs
    have e2 := congrArg List.length hds
    simp only [TSel.letters, List.length_map] at e1 e2
    omega
  have hstrip : stripSelL fs ds sC = fs ++ (sC ++ ds.reverse) := stripSelL_eq fs ds sC hlen
  have hout : stripOut far dualL nextPort W Q Y = W.map far ++ (Y ++ (W.map dualL).reverse) :=
    stripOut_eq far dualL nextPort W Q Y
  have hsel : T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ) =
      T.selWord readers hreaders (stripSelL fs ds sC) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ) := by
    rw [hstrip, hout]
  have ev' : (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).letters =
      T.word (stripOut far dualL nextPort W Q Y) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ) := by
    rw [hout]
    exact ev
  rw [T.mrow_readStrip_eq_nest_of_sel laws ML far dualL nextPort gate gl couponOutL hA hT hR couponLetters hgl hgate
    htop W Q eC ρ lin ℓ hc h s tu htu _ (by rw [← htv]) ev ev' c,
    ML.mrow_congr_sel _ hsel ev' (T.letters_selWord readers hreaders _ _
      (letters_stripSelL far dualL nextPort W Q fs ds sC Y hfs hds hsC)) c]
  have hcC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ (W.map dualL).reverse ρ) eC ℓ.2.2.2.2.2.1 := hc.2.1.2.1.1
  rw [T.mrow_nestStrip_ne_zero_iff_of_good ML far dualL nextPort gate good hA hT hR htop htot
    (Expr.top eC ℓ.2.2.2.2.2.1) (fun x y => x.2.val = y.2.val) hB W Q hgood eC ℓ.2.2.2.2.2.1 rfl ρ ρC hρC
    (nestLabL far dualL nextPort gate gl W Q eC ℓ.2.2.2.2.2.1)
    (T.nestLabL_consistent laws far dualL nextPort gate gl hA hgl htop W Q eC ρ ℓ.2.2.2.2.2.1 hcC)
    (nestCLabL_nestLabL far dualL nextPort gate gl W Q eC ℓ.2.2.2.2.2.1) fs ds sC hfs hds hsC
    (fun x hx => hl x (hsel ▸ hx)) lin h s c]
  rw [T.zip_typed_iff readers hreaders _ fs ds _ ρ hlen, hout]

/-- **The support of a read word subdivision at a reached column, at the lifts**
(Lemmas 14.37 and 14.36, at a word subdivision): the
column is reached at the lift of the output and the row is nonzero exactly when, on the typed ends of the output
selected word, the far slots moved back by the top label of the child agree with the dual slots, and the forced block
of the column under the typed dual selections is reached at the lift of the child with the row of the child nonzero
there, the child read at any input list. -/
theorem reached_mrow_readStrip_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {dual : Fin R₀.letters → Fin R₀.letters} (hL : T.TotalLines M dual)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (good : Fin R₀.letters → List (Fin R₀.letters) → Prop)
    (hB : ∀ (ρ : H) (a : Fin R₀.letters) (Q : List (Fin R₀.letters)), good a Q →
      ∀ (ℓg : Expr.Labels R.Perms readers (gate a Q)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      ∀ (lin : H) (h : R.Perms) (s : H) (i : Fin (readers (far a))) (j : Fin (readers (dualL a))),
      (i.val = j.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩] (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0 →
        ∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q = 0) ∧
      (i.val ≠ j.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩] (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0))
    (W Q : List (Fin R₀.letters)) (hgood : GoodWord nextPort good W Q) {Y : List (Fin R₀.letters)}
    (eC : Expr R₀.signature (innerPort nextPort W Q) Y)
    (ρ ρC : H) (hρC : ρC = leftLift T.σ (W.map dualL).reverse ρ)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (readFold far dualL nextPort gate W Q)
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ)
    (tu : TSel readers) (htu : tu.letters = Q) (tv : TSel readers)
    (htv : tv = T.outSelL readers hreaders couponOutL ρ (Expr.comp (readFold far dualL nextPort gate W Q)
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ tu)
    (htvl : tv.letters = W.map far ++ (Y ++ (W.map dualL).reverse))
    (hl : ∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ),
      M.isLine x.1)
    (lin : H) (h : R.Perms) (s : H)
    (ev : (T.selWord readers hreaders tv (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).letters =
      T.word (W.map far ++ (Y ++ (W.map dualL).reverse)) (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
    (tvC : TSel readers) (htvC : tvC = (tv.drop W.length).take Y.length) (linC : H) (hC : R.Perms) (sC' : H)
    (evC : (T.selWord readers hreaders tvC (leftLift T.σ Y ρC)).letters = T.word Y (leftLift T.σ Y ρC))
    (c : Fin M.blocks) :
    (T.Reached M ρ c ∧ ML.mrow (T.typedVal laws mat A readers hreaders lin ρ
        (Expr.comp (readFold far dualL nextPort gate W Q)
          (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)) ev c ≠ 0) ↔
      (∀ x ∈ List.zip ((T.selWord readers hreaders tv (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).take
          W.length) ((T.selWord readers hreaders tv
            (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).reverse.take W.length),
          (R.readerAct (Expr.top eC ℓ.2.2.2.2.2.1)⁻¹ x.1.1 x.1.2).val = x.2.2.val) ∧
      ∃ b, forcedBlock M ((T.selWord readers hreaders tv
          (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).reverse.take W.length) c = some b ∧
        (T.Reached M ρC b ∧ ML.mrow (T.typedVal laws mat A readers hreaders linC ρC eC ℓ.2.2.2.2.2.1 hC sC')
          (T.selWord readers hreaders tvC (leftLift T.σ Y ρC)) evC b ≠ 0) := by
  obtain ⟨fs, sC, ds, hdec, hfs, hsC, hds⟩ := exists_strip_split readers tv (W.map far) Y (W.map dualL) htvl
  subst hdec
  have hfl : fs.length = W.length := by
    have e := congrArg List.length hfs
    simpa [TSel.letters] using e
  have hdl : ds.length = W.length := by
    have e := congrArg List.length hds
    simpa [TSel.letters] using e
  have hsl : sC.length = Y.length := by
    have e := congrArg List.length hsC
    simpa [TSel.letters] using e
  have hmid : ((fs ++ (sC ++ ds.reverse)).drop W.length).take Y.length = sC := by
    rw [List.drop_left' hfl, List.take_left' hsl]
  rw [hmid] at htvC
  subst tvC
  have hword : W.map far ++ (Y ++ (W.map dualL).reverse) = fs.letters ++ (sC.letters ++ ds.letters.reverse) := by
    rw [hfs, hsC, hds]
  have htake : (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).take W.length =
      T.selWord readers hreaders fs (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ) := by
    rw [hword, ← hfl]
    exact T.selWord_strip_take readers hreaders fs ds sC ρ
  have hdual : (T.selWord readers hreaders (fs ++ (sC ++ ds.reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ)).reverse.take W.length =
      T.dualSelL readers hreaders ds ρ := by
    rw [hword, ← hdl]
    exact T.selWord_strip_dual readers hreaders fs ds sC ρ
  have hlD : ∀ x ∈ T.dualSelL readers hreaders ds ρ, M.isLine x.1 := by
    intro x hx
    rw [← hdual] at hx
    exact hl x (List.mem_reverse.mp (List.mem_of_mem_take hx))
  have htot : ∀ (l : H) (b : Fin R₀.letters), M.isLine (T.lo l b) → ∀ (i : Fin (R.readerCount (T.lo l b)))
      (c : Fin M.blocks), ∃ b', M.leftOf [⟨T.lo l b, i⟩] c = some b' := by
    intro l b hx i c
    obtain ⟨e, he⟩ := hL.exists_equiv l b hx i
    exact ⟨e c, he c⟩
  have hcore := T.mrow_readStrip_ne_zero_iff laws ML far dualL nextPort gate gl couponOutL hA hT hR couponLetters hgl
    hgate htop htot good hB W Q hgood eC ρ ρC lin hρC ℓ hc h s tu htu fs ds sC hfs hds hsC htv hl ev c
  have hds' : (TSel.letters ds).reverse = (W.map dualL).reverse := by rw [hds]
  rw [htake, hdual]
  constructor
  · rintro ⟨hr, hX⟩
    obtain ⟨hdg, b, hb, hXC⟩ := hcore.mp hX
    refine ⟨hdg, b, hb, ?_, ?_⟩
    · have := reached_forcedBlock ds ρ c b hr hlD hb
      rw [hds'] at this
      rw [hρC]
      exact this
    · exact (T.mrow_typedVal_ne_zero_iff ML hA _ _ ρC eC ℓ.2.2.2.2.2.1 _ _ _ _ _ _ b).mpr hXC
  · rintro ⟨hdg, b, hb, hrb, hXC⟩
    refine ⟨reached_of_forcedBlock hL ds ρ c b (by rw [hds', ← hρC]; exact hrb) hlD hb, hcore.mpr ⟨hdg, b, hb, ?_⟩⟩
    exact (T.mrow_typedVal_ne_zero_iff ML hA _ _ ρC eC ℓ.2.2.2.2.2.1 _ _ _ _ _ _ b).mp hXC

end Read

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
