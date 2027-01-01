module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntArms
public import SymPlGH.Paper.Section14PlusDiscRotSidesSync

/-! # Typed images of the ports and the successive currents of a side -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    {α : Type} (R : α → Fin RT.letters → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖

structure EntBankLaws : Prop where
  bank : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters
  closed : ∀ Y M, Cat.bank M → Cat.bank (Cat.trW Y M)
  sigma : ∀ M, Cat.bank M → T.σ (P.X.letterOf (M, false)) = 1
  dual : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹
  lo : ∀ (l : H) (x : Letter), T.lo (T.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) =
      RT.dual (T.lo l (P.X.letterOf x))

def EntMarks (img : ℕ × ℕ → α) (s : CExpr P.R.signature) (o : ℕ) (l : H) : Prop :=
  ∀ x a, 𝐄 l s o x a → R (img x) a

def EntPortMarks (pI : ℕ → ℕ → α) (D : List (ℕ × Bool)) (t : ℕ) (l : H) : Prop :=
  ∀ pre q suf, D = pre ++ q :: suf → ∀ j a,
    (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) (𝐋 l suf)))[j]? = some a → R (pI (t + pre.length) j) a

def EntCurrMarks (sI : ℕ → α) (D : List (ℕ × Bool)) (M t : ℕ) (l : H) : Prop :=
  ∀ m ≤ D.length, R (sI (t + m))
    (T.lo (𝐋 l (D.drop m)) (P.X.letterOf (Cat.trF ws (D.drop m) M, false)))

variable {Cat ws T R} {pI : ℕ → ℕ → α} {sI : ℕ → α} {D : List (ℕ × Bool)}
    {o t M N : ℕ} {l : H}
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐩𝐦" => EntPortMarks Cat ws T R pI
local notation "𝐬𝐦" => EntCurrMarks Cat ws T R sI

theorem EntBankLaws.trF (h : EntBankLaws Cat T) (D : List (ℕ × Bool)) (hM : Cat.bank M) :
    Cat.bank (Cat.trF ws D M) := by
  induction D with
  | nil => exact hM
  | cons a D ih => exact h.closed _ _ ih

theorem EntBankLaws.sigma_neg (h : EntBankLaws Cat T) (hM : Cat.bank M) :
    T.σ (P.X.letterOf (M, true)) = 1 := by
  exact (h.dual (M, false)).trans (by rw [h.sigma M hM, inv_one])

theorem EntBankLaws.lo_neg (h : EntBankLaws Cat T) (hM : Cat.bank M) (l : H) :
    T.lo l (P.X.letterOf (M, true)) = RT.dual (T.lo l (P.X.letterOf (M, false))) := by
  have hh := h.lo l (M,false)
  rw [h.sigma M hM, one_mul] at hh
  exact hh

theorem entMark_isLetter {s : CExpr P.R.signature} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : 𝐄 l s o x a) : IsLetterOf 𝐖 s o x := by
  obtain ⟨e, he, k, hk⟩ := h
  have ha : IsLetterOf 𝐖 e.2.1 e.1 x := by
    rcases hk with ⟨hx, -⟩ | ⟨hx, -⟩
    · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
      exact runSrc_isLetter _ _ _ (List.mem_of_getElem? hz)
    · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
      exact runTgt_isLetter _ _ _ (List.mem_of_getElem? hz)
  clear hk
  induction s generalizing o l with
  | comp f g hf hg =>
    simp only [leafInfo, List.mem_append] at he
    exact he.elim (fun h => (hf h).compL) (fun h => (hg h).compR)
  | tensor f g hf hg =>
    simp only [leafInfo, List.mem_append] at he
    exact he.elim (fun h => (hf h).tensL) (fun h => (hg h).tensR)
  | _ => simp only [leafInfo, List.mem_singleton] at he; subst e; exact ha

theorem EntMarks.congr {img img' : ℕ × ℕ → α} {s : CExpr P.R.signature}
    (h : 𝐦 img s o l) (he : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount s → img' x = img x) :
    𝐦 img' s o l := by
  intro x a ha
  obtain ⟨hx, hy, -⟩ := entMark_isLetter ha
  rw [he x hx hy]
  exact h _ _ ha

theorem EntMarks.comp {img : ℕ × ℕ → α} {f g : CExpr P.R.signature}
    (hf : 𝐦 img f o l) (hg : 𝐦 img g (o + leafCount f) l) :
    𝐦 img (.comp f g) o l := by
  intro x a ⟨e,he,k,hk⟩
  simp only [leafInfo, List.mem_append] at he
  exact he.elim (fun h => hf _ _ ⟨e,h,k,hk⟩) (fun h => hg _ _ ⟨e,h,k,hk⟩)

theorem EntMarks.tensor {img : ℕ × ℕ → α} {f g : CExpr P.R.signature}
    (hf : 𝐦 img f o (permLift (𝐨 g) l)) (hg : 𝐦 img g (o + leafCount f) l) :
    𝐦 img (.tensor f g) o l := by
  intro x a ⟨e,he,k,hk⟩
  simp only [leafInfo, List.mem_append] at he
  exact he.elim (fun h => hf _ _ ⟨e,h,k,hk⟩) (fun h => hg _ _ ⟨e,h,k,hk⟩)

end SymPlGH.Paper.Section14Record
