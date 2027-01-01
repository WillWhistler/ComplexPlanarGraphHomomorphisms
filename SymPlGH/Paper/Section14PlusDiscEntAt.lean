module

public import SymPlGH.Paper.Section14PlusDiscEntAssembly
public import SymPlGH.Paper.Section14PlusDiscEntCloseStep
public import SymPlGH.Paper.Section14PlusDiscEntRotateStep
public import SymPlGH.Paper.Section14PlusDiscFamilyEntBranch
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetStep

/-!
# The typed letters of the images of the letters of `D⁺`, with the entries of the ext nodes (Section 14.10, Lemma 14.47)

With the letter entries of the maps of rotated forms, the rotations, the closings and the detached trees
(`Record.rotExtLetterEs`), the steps of the closings (`Record.entStep_close`), the rotations (`Record.entStep_rotate`),
the detached trees (`Record.entStep_detached`) and the maps of rotated forms (`Record.entInv_rotMap_at`) join those of `Record.hent_of_kinds_at` (`Record.hent_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐞" => Record.rotExtLetterEs Cat K r (Record.discLeg Cat K r) cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r)
  (Record.detachedLetterEs Cat K r (Record.discLeg Cat K r) cands)
local notation "𝐌" => Record.letterMapD' Cat K r 𝐋 cands 𝐞 g 𝐜𝐃
local notation "𝐄𝐈" => Record.EntInv Cat K r 𝐋 cands 𝐞 g T 𝐈 𝐎 P.X U Δr
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o'

/-- **The typed letters of the images at the root**, with the entries of the ext nodes, from the steps of the cups
placed in a front. -/
theorem Record.hent_at (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hB : EntBankLaws Cat T) (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hlin : r.ExprsLinear) (hshape : ExprsTgtShape r.exprs)
    (hnil : ∀ p < r.program.length, r.program.word p ≠ [])
    (htrans : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hext : ∀ base o tag args x y, g base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r 𝐋 cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, g base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    (hΔ : (Record.partsAt' Cat 𝐋 cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) → 𝐄𝐈 i o) :
    ∀ x a, U x → LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a :=
  have hg : ∀ b o p u v, g b o rotOneTag [p, u, v] (o, p) = some (b + u, v) := fun b o p u v => by
    rw [hmap1]; exact extMapOne_eq
  have hconv : ∀ i o, ((∃ m a, r.exprs[i]? = some (.apply m a)) ∨ (∃ a b, r.exprs[i]? = some (.mcomp a b))) →
      ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r 𝐋 cands 𝐞 Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r 𝐋 cands 𝐞 Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
    intro i o h
    apply Record.hconv_of_parts
    rcases h with ⟨m, a, he⟩ | ⟨a, b, he⟩
    · rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat 𝐋 cands K r i a)
        (Record.envParts' Cat 𝐋 cands K r i m) with h0 | ⟨l, bb, -, -, hd⟩
      · exact Or.inl ((Record.partsAt'_apply he).trans h0)
      · exact Or.inr ⟨_, (Record.partsAt'_apply he).trans hd⟩
    · rcases Record.partsAt'_mcomp (Cat := Cat) (leg := 𝐋) (cands := cands) (K := K) he with
        ⟨Δ, t, -, -, -, hP⟩ | hP
      · exact Or.inr ⟨Δ, hP⟩
      · rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat 𝐋 cands K r i a)
          (Record.envParts' Cat 𝐋 cands K r i b) with h0 | ⟨l, bb, -, -, hd⟩
        · exact Or.inl (hP.trans h0)
        · exact Or.inr ⟨_, hP.trans hd⟩
  Record.hent_of_kinds_at code hact hone hB.dual hB.lo hds hvR hdR HD hshape hext hap hΔ hx hw hnc hrot hS hconv (Record.letterEs'_body_c1 Cat K r 𝐋 cands)
    hplaceCup
    (Record.entStep_rotate code hact hone hB.dual hB.lo hds hvR hdR HD hnc hrot hS hext hap hg)
    (Record.entStep_close code hact hone hB.dual hvR hdR HD hnc hrot hS hext hap hg)
    (Record.entStep_detached code hact hone hB.dual hB.lo hds hσc hdR HD HD.pieces.listed hU hUl hext hap hmap1)
    (Record.entInv_rotMap_at code hB hσc hds hact hone hvR hdR HD hnc hrot hS hlin hshape hnil htrans htr hext hap hg)

end SymPlGH.Paper.Section14Record
