module

public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14PlusDiscChiWire
public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14PlusDiscPathLeaves

/-!
# The target of the disc of the map of a rotated form (Section 14.10, Lemma 14.47)

The target letters of the written-out term of a disc with a local tensor in front (C1) are those of the disc inside
(`runTgt_flatten_local`); those of a wrap are the identities of the wrapping string, the target of the disc inside and
the identities of its dual (`runTgt_flatten_wrap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ : WordProgram)

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐊" => plusKinds Cat ws₀
local notation "𝐟" => flatten Cat ws₀

theorem runTgt_idPorts_nil (o : ℕ) : runTgt 𝐖 (Cat.idPorts ws₀ []) o = [] := by
  simp [PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws₀]

theorem runSrc_idPorts_nil (o : ℕ) : runSrc 𝐖 (Cat.idPorts ws₀ []) o = [] := by
  simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws₀]

/-- **The target of a disc with a local tensor in front** is the target of the disc inside. -/
theorem runTgt_flatten_local (p : Word) (lam : Term Letter (Section14Composite.Piece P)) (Δ : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    runTgt 𝐖 (𝐟 ((Disc.local p (some lam) (.disc Δ .nil)).term 𝐊)) o =
      runTgt 𝐖 (𝐟 (Δ.term 𝐊)) (o + leafCount (𝐟 lam)) := by
  simp [Disc.term, Body.term, flatten, runTgt, Section14Composite.leafPorts, runTgt_idPorts_nil]

/-- **The target of a wrap**: the identities of the wrapping string, the target of the disc inside, the identities of
its dual. -/
theorem runTgt_flatten_wrap (p X : Word) (chi : Term Letter (Section14Composite.Piece P)) (Δ : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    runTgt 𝐖 (𝐟 ((Disc.wrap p X chi Δ).term 𝐊)) o =
      let o₁ := o + leafCount (𝐟 (.tensor (.ident p) (.atom (𝐊.cup X)))) +
        leafCount (𝐟 (.tensor chi (.ident (dualStr 𝐊 X))))
      runTgt 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ X)) o₁ ++
        (runTgt 𝐖 (𝐟 (Δ.term 𝐊)) (o₁ + leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ X))) ++
          runTgt 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (dualStr 𝐊 X)))
            (o₁ + leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ X)) + leafCount (𝐟 (Δ.term 𝐊)))) := by
  simp only [Disc.term, flatten, runTgt, leafCount]

variable {Cat ws₀}

section Tgt

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cD : CExpr P.R.signature} {yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes 1 cD yD

/-- **The target of the map of a rotated form**: its target letters are those of the identities after the caps of the
ports; each carried to the letter at its place in the target of the disc gives the target clause. -/
theorem rotPorts_tgt_of {S Cq G P₁ Q J Pp : CExpr P.R.signature} {ps : List (ℕ × Bool)} {IdR tD : CExpr P.R.signature}
    {o oD : ℕ}
    (hR : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runTgt 𝐖 IdR (o + leafCount (CExpr.tensor S Cq) + leafCount (CExpr.tensor G P₁) +
        leafCount (CExpr.tensor Q (.tensor J Pp)) + leafCount (Cat.capPorts ws₀ ps)))[k]? = some x → U x.1 →
      ∃ z, ((runTgt 𝐖 tD oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1) :
    ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runTgt 𝐖 (.comp (.tensor S Cq) (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J Pp))
        (.tensor (Cat.capPorts ws₀ ps) IdR)))) o)[k]? = some x → U x.1 →
      ∃ z, ((runTgt 𝐖 tD oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 := by
  intro k x hx hu
  simp only [runTgt, runTgt_capPorts Cat ws₀, List.nil_append] at hx
  exact hR k x (by simpa only [Nat.add_assoc] using hx) hu

end Tgt

section Shift

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The place in the target of `c` where the target of the part at the path `p` starts**, where the path runs only
through second arms of composites and arms of tensor products (the target of `c` contains that of the part). -/
def tgtShift : CExpr S → List Step → ℕ → Option ℕ
  | _, [], _ => some 0
  | .comp f g, .compR :: p, o => tgtShift g p (o + leafCount f)
  | .tensor f _, .tens_l :: p, o => tgtShift f p o
  | .tensor f g, .tens_r :: p, o => (tgtShift g p (o + leafCount f)).map ((runTgt ws f o).length + ·)
  | _, _, _ => none

/-- **The target of the part at a path is a segment of the target of the whole.** -/
theorem runTgt_tgtShift : ∀ (c : CExpr S) (p : List Step) (o s : ℕ) (e : CExpr S), tgtShift ws c p o = some s →
    compressedSub c p = some e → ∀ m < (runTgt ws e (compressedBase c p o)).length,
      (runTgt ws c o)[s + m]? = (runTgt ws e (compressedBase c p o))[m]?
  | c, [], o, s, e, hs, he, m, _ => by
      simp only [tgtShift, Option.some.injEq] at hs
      simp only [compressedSub, Option.some.injEq] at he
      subst hs he
      simp [compressedBase]
  | .comp f g, .compR :: p, o, s, e, hs, he, m, hm => by
      simp only [tgtShift] at hs
      simp only [compressedSub] at he
      simp only [compressedBase] at hm ⊢
      simp only [runTgt]
      exact runTgt_tgtShift g p _ s e hs he m hm
  | .tensor f g, .tens_l :: p, o, s, e, hs, he, m, hm => by
      simp only [tgtShift] at hs
      simp only [compressedSub] at he
      simp only [compressedBase] at hm ⊢
      have h := runTgt_tgtShift f p o s e hs he m hm
      have hlt : s + m < (runTgt ws f o).length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at h
        exact (List.getElem?_eq_none_iff.mp h.symm).not_gt hm |>.elim
      simp only [runTgt]
      rw [List.getElem?_append_left hlt, h]
  | .tensor f g, .tens_r :: p, o, s, e, hs, he, m, hm => by
      simp only [tgtShift] at hs
      simp only [compressedSub] at he
      simp only [compressedBase] at hm ⊢
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [runTgt]
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact runTgt_tgtShift g p _ s' e hs' he m hm
  | .comp _ _, .compL :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .comp _ _, .tens_l :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .comp _ _, .tens_r :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .tensor _ _, .compL :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .tensor _ _, .compR :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .occ _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .read _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .select _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .identity _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .cup _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .cap _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs
  | .table _ _ _, _ :: _, _, _, _, hs, _, _, _ => by simp [tgtShift] at hs

/-- **The place of the target of a part at a path followed by more steps.** -/
theorem tgtShift_append : ∀ (c : CExpr S) (p q : List Step) (o s t : ℕ) (e : CExpr S),
    tgtShift ws c p o = some s → compressedSub c p = some e → tgtShift ws e q (compressedBase c p o) = some t →
      tgtShift ws c (p ++ q) o = some (s + t)
  | c, [], q, o, s, t, e, hs, he, ht => by
      simp only [tgtShift, Option.some.injEq] at hs
      simp only [compressedSub, Option.some.injEq] at he
      subst hs he
      simpa [compressedBase] using ht
  | .comp f g, .compR :: p, q, o, s, t, e, hs, he, ht => by
      simp only [tgtShift] at hs ⊢
      simp only [compressedSub] at he
      simp only [compressedBase] at ht
      exact tgtShift_append g p q _ s t e hs he ht
  | .tensor f g, .tens_l :: p, q, o, s, t, e, hs, he, ht => by
      simp only [tgtShift] at hs ⊢
      simp only [compressedSub] at he
      simp only [compressedBase] at ht
      exact tgtShift_append f p q o s t e hs he ht
  | .tensor f g, .tens_r :: p, q, o, s, t, e, hs, he, ht => by
      simp only [tgtShift] at hs ⊢
      simp only [compressedSub] at he
      simp only [compressedBase] at ht
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
      rw [List.cons_append, tgtShift, tgtShift_append g p q _ s' t e hs' he ht]
      simp [Nat.add_assoc]
  | .comp _ _, .compL :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .comp _ _, .tens_l :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .comp _ _, .tens_r :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .tensor _ _, .compL :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .tensor _ _, .compR :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .occ _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .read _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .select _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .identity _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .cup _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .cap _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs
  | .table _ _ _, _ :: _, _, _, _, _, _, hs, _, _ => by simp [tgtShift] at hs

end Shift

end SymPlGH.Paper.Section14Record
