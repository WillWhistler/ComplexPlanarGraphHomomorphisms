module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintRules
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot

/-!
# Colourings of the legs, the identities and the crossings of `D⁺` (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

The colourings of the pieces of the expansion of a detached node of `D⁺` (`detachedPlusE`), with any colours where
nothing is joined: the legs of a local tensor pass the colours of their letters with the moves of the letters
(`paintOK_readsAt`), so a local tensor with its legs takes any colours at its two ends (`paintOK_wrapOcc`); an identity
of ports keeps the colours (`paintOK_idPorts`); a crossing of a colour letter from the right with a port takes the
colours `U ++ [a]` to `[b] ++ U` (`paintOK_crossP`), and so does the crossing with a string of ports
(`paintOK_crossLeftRev`); the inverse crossing takes `[a] ++ U` to `U ++ [b]` (`paintOK_crossPinv`), through the
colours `U ++ reverse U ++ [a] ++ U` and `U ++ [b] ++ reverse U ++ U`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Vectors of colours -/

/-- **Two vectors of colours one after the other**, the first of length `n`. -/
def vcat (n : ℕ) (V W : ℕ → SiteColour) : ℕ → SiteColour := fun j => if j < n then V j else W (j - n)

theorem vcat_lt {n j : ℕ} (V W : ℕ → SiteColour) (h : j < n) : vcat n V W j = V j := by simp [vcat, h]

theorem vcat_add (n j : ℕ) (V W : ℕ → SiteColour) : vcat n V W (n + j) = W j := by
  simp [vcat]

theorem vcat_ge {n j : ℕ} (V W : ℕ → SiteColour) (h : n ≤ j) : vcat n V W j = W (j - n) := by
  simp [vcat, show ¬ j < n by omega]

/-- **The vector of one colour.** -/
def vone (a : SiteColour) : ℕ → SiteColour := fun _ => a

section Rail

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)}

set_option hygiene false in
local notation "𝐏𝐎" => PaintOK T code act inProgram outP X ws passes y (fun _ _ => True)

theorem paintOK_congr_vec {ρ : H} {e : CExpr Q.R.signature} {vb o : ℕ} {S S' Tg Tg' : ℕ → SiteColour}
    (hT : ∀ j < (runTgt ws e o).length, Tg j = Tg' j) (hS : ∀ j < inLen ws e, S j = S' j)
    (h : 𝐏𝐎 ρ e vb o S Tg) : 𝐏𝐎 ρ e vb o S' Tg' := by
  obtain ⟨F, ⟨ht, hs, hi⟩, hg⟩ := h
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, hi⟩, hg⟩
  · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hx
    rw [ht j x hx, hT j (List.getElem?_eq_some_iff.mp hw).1]
  · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hx
    have := (List.getElem?_eq_some_iff.mp hw).1
    rw [length_runSrc] at this
    rw [hs j x hx, hS j this]

/-- **The move past an occurrence-free arm is the identity.** -/
theorem armMove_occFree_at (hactOne : ∀ t, act t 1 = 1) {f g : CExpr Q.R.signature} (hg : OccFree g = true) (ρ : H)
    (vb j : ℕ) : armMove T code act inProgram outP X ws f g ρ y vb j = 1 :=
  congrFun (armMove_occFree (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X) (ws := ws)
    hactOne f g hg ρ y vb) j

/-- **A leaf of one letter passing it** (an identity of one letter, a reader, a single selection) passes the colour. -/
theorem paintOK_pass {ρ : H} {e : CExpr Q.R.signature} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (he : (∃ b, e = .read b) ∨ (∃ b, e = .select [b]) ∨ (∃ w, e = .identity w ∧ (portWordAt ws w).length = 1))
    (hST : Tg 0 = S 0) : 𝐏𝐎 ρ e vb o S Tg := by
  rcases he with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, hw⟩
  · exact paintOK_read hST trivial trivial (fun _ => trivial)
  · exact paintOK_select (fun _ => hST) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
  · exact paintOK_identity (fun j hj => by obtain rfl : j = 0 := by omega
                                           exact hST) (fun _ _ => trivial) (fun _ => trivial)

/-- **A leg passes the colours of its letters.** -/
theorem paintOK_legPiece {ρ : H} {e : CExpr Q.R.signature} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (he : legPiece e = true) (hST : ∀ j < inLen ws e, Tg j = S j) : 𝐏𝐎 ρ e vb o S Tg := by
  have hsh : (∃ b, e = .read b) ∨ (∃ ls, e = .select ls) ∨ (∃ w, e = .identity w) := by
    cases e <;> simp_all [legPiece]
  rcases hsh with ⟨b, rfl⟩ | ⟨ls, rfl⟩ | ⟨w, rfl⟩
  · exact paintOK_read (hST 0 (by simp [inLen])) trivial trivial (fun _ => trivial)
  · refine paintOK_select (fun h => hST 0 ?_) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
    simp only [inLen, h]; omega
  · exact paintOK_identity (fun j hj => hST j hj) (fun _ _ => trivial) (fun _ => trivial)

theorem length_runTgt_legPiece {e : CExpr Q.R.signature} (he : legPiece e = true) (o : ℕ) :
    (runTgt ws e o).length = inLen ws e := by
  cases e <;> simp_all [legPiece, runTgt, inLen, lettersAt]

theorem srcMoves_legPiece {e : CExpr Q.R.signature} (he : legPiece e = true) (ρ : H) (vb j : ℕ) :
    srcMoves T code act inProgram outP X ws ρ e vb y j = [] := by
  cases e <;> simp_all [legPiece, srcMoves]

/-- **Legs pass the colours with the moves of the letters.** -/
theorem paintOK_readsAt (lg : ℕ → Letter → CExpr Q.R.signature) (hleg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (u : Word) (off : ℕ) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour),
      (∀ j, Tg j = SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg off u) vb y j))
        (S j)) →
      𝐏𝐎 ρ (Cat.readsAt ws₀ lg off u) vb o S Tg
  | [], off, ρ, vb, o, S, Tg, h => by
      simp only [PlusCatalogue.readsAt]
      refine paintOK_identity (fun j _ => ?_) (fun _ _ => trivial) (fun _ => trivial)
      rw [h j]
      simp [PlusCatalogue.readsAt, srcMoves, movesPerm, SiteColour.push_one]
  | a :: rest, off, ρ, vb, o, S, Tg, h => by
      simp only [PlusCatalogue.readsAt] at h ⊢
      have hlt := length_runTgt_legPiece (ws := ws) (hleg off a) o
      refine paintOK_tensor (Sf := fun j => SiteColour.push (armMove T code act inProgram outP X ws (lg off a)
          (Cat.readsAt ws₀ lg (off + 1) rest) ρ y vb j) (S j)) (Tf := Tg)
        (Sg := fun j => S (inLen ws (lg off a) + j)) (Tg' := fun j => Tg ((runTgt ws (lg off a) o).length + j))
        (paintOK_legPiece (hleg off a) fun j hj => ?_) (paintOK_readsAt lg hleg rest (off + 1) ρ _ _ _ _ fun j => ?_)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      · rw [h j, movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ _ _ vb y j hj, srcMoves_legPiece (hleg off a),
          movesPerm, one_mul]
      · rw [h, hlt]
        simp only [srcMoves, show ¬ (inLen ws (lg off a) + j < inLen ws (lg off a)) by omega, ↓reduceIte,
          show inLen ws (lg off a) + j - inLen ws (lg off a) = j by omega]

/-- **A local tensor with its legs takes any colours at its two ends.** -/
theorem paintOK_wrapOcc (lg : ℕ → Letter → CExpr Q.R.signature) (hleg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin Q.R.signature.coupons) (u v : Word) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour) :
    𝐏𝐎 ρ (Cat.wrapOcc ws₀ lg k u v) vb o S Tg := by
  unfold PlusCatalogue.wrapOcc
  refine paintOK_comp (paintOK_readsAt Cat ws₀ lg hleg u 0 ρ vb o S _ fun j => rfl) ?_
  refine paintOK_comp (W := fun j => SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ
      (Cat.readsAt ws₀ lg u.length v) (vb + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k))
      y j))⁻¹ (Tg j))
    (paintOK_occ (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial))
    (paintOK_readsAt Cat ws₀ lg hleg v u.length ρ _ _ _ _ fun j => ?_)
  rw [SiteColour.push_push_inv]

/-- **An identity of ports keeps the colours.** -/
theorem paintOK_idPorts (hactOne : ∀ t, act t 1 = 1) :
    ∀ (Ys : List (ℕ × Bool)) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), (∀ j, Tg j = S j) →
      𝐏𝐎 ρ (Cat.idPorts ws₀ Ys) vb o S Tg
  | [], ρ, vb, o, S, Tg, h => paintOK_identity (fun j _ => h j) (fun _ _ => trivial) (fun _ => trivial)
  | [p], ρ, vb, o, S, Tg, h => paintOK_identity (fun j _ => h j) (fun _ _ => trivial) (fun _ => trivial)
  | p :: q :: ps, ρ, vb, o, S, Tg, h => by
      simp only [PlusCatalogue.idPorts]
      refine paintOK_tensor (Sf := S) (Tf := Tg) (Sg := fun j => S (inLen ws (CExpr.identity (S := Q.R.signature) p) + j))
        (Tg' := fun j => Tg ((runTgt ws (CExpr.identity (S := Q.R.signature) p) o).length + j))
        (paintOK_identity (fun j _ => h j) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_idPorts hactOne (q :: ps) ρ _ _ _ _ fun j => ?_) (fun _ _ => rfl) (fun _ => rfl) (fun j _ => ?_)
        (fun _ => rfl)
      · rw [h]
        congr 1
        simp [runTgt, lettersAt, inLen]
      · rw [armMove_occFree_at hactOne (occFree_idPorts Cat ws₀ _), SiteColour.push_one]

/-- **A table of `D⁺` passing the letters after its first** takes the colours `U ++ [a]` to `[b] ++ U`. -/
theorem paintOK_plusTable {ρ : H} {l : ℕ} {s t : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hst : (portWordAt ws t).length ≤ (portWordAt ws s).length + 1)
    (hT : ∀ j, 0 < j → j < (portWordAt ws t).length → Tg j = S (j - 1)) :
    PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ _ => True) ρ (.table l s t) vb o S Tg :=
  paintOK_table (fun j hj hp => by
      obtain ⟨h0, hc⟩ := hp
      rw [hc]
      exact ⟨by omega, hT j h0 hj⟩)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)

end Rail

end SymPlGH.Paper.Section14Record
