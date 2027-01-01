module

public import SymPlGH.Paper.Section14PlusDiscEntKinds
public import SymPlGH.Paper.Section14PlusDiscEntIdentNode
public import SymPlGH.Paper.Section14PlusDiscEntMcomp

/-!
# The typed letters of the images of the letters of `D⁺`, at the disc of the root (Section 14.10, Lemma 14.47)

With the legs of the disc (`Record.discLeg`), in a disc of the root that is valid and whose parts denote their values,
the steps of the fixed nodes, the fixed maps, the cups, the identities, the scalars, the applications, the
juxtapositions and the tensor products of maps are those of `Record.entInv_fixed_at`, `Record.entInv_cup_at`,
`Record.entInv_ident_at`, `Record.entInv_scalar_at`, `Record.entInv_apply_at`, `Record.entInv_juxt_at` and
`Record.entInv_mtensor_at`; a bend does not occur. From the steps of the remaining kinds (a cup placed in a front, a
rotation, a closing, a detached tree, a map of rotated forms), every typed letter of a letter of `U` has a typed letter of the same sort at its image in the
written-out disc of the root (`Record.hent_of_kinds_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r 𝐋 cands ext extMap 𝐜𝐃
local notation "𝐄𝐈" => Record.EntInv Cat K r 𝐋 cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o'

/-- **The typed letters of the images at the root, at the disc of the root**, from the steps of the remaining kinds. -/
theorem Record.hent_of_kinds_at (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r)
    (hshape : ExprsTgtShape r.exprs)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r 𝐋 cands ext r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hΔ : (Record.partsAt' Cat 𝐋 cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hconv : ∀ i o, ((∃ m a, r.exprs[i]? = some (.apply m a)) ∨ (∃ a b, r.exprs[i]? = some (.mcomp a b))) →
      ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r 𝐋 cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r 𝐋 cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)), Record.partsAt' Cat 𝐋 cands K r i = discParts Δ →
      (Record.letterEs' Cat K r 𝐋 cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r 𝐋 cands ext i o).1)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐏𝐫𝐞 i) →
      𝐄𝐈 i o) :
    ∀ x a, U x → LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a := by
  have hbelow : ∀ {i : ℕ} {e : ENode}, r.exprs[i]? = some e → e.NodesBelow r.program.length :=
    fun he => HD.below _ (List.mem_of_getElem? he)
  refine Record.hent_of_entKinds hΔ hx hw (Record.entStep_of_kinds ?_ ?_ ?_ ?_ ?_ ?_ hplaceCup hrotate hclose ?_ ?_
    hdetached ?_ ?_ hrotMap)
  · intro i o t s g hwi he _
    exact Record.entInv_fixed_at code hact hone hσ hdR hext hap (Or.inl he) hwi
  · intro i o t s g hwi he _
    exact Record.entInv_fixed_at code hact hone hσ hdR hext hap (Or.inr he) hwi
  · intro i o p hwi he _
    exact Record.entInv_cup_at hσ hdualL hds code hact hone hdR hext hap HD.pieces.listed he hwi (hbelow he)
  · intro i o p hwi he _
    exact Record.entInv_ident_at hσ hvR hdR HD.pieces hext hap HD.pieces.listed he hwi (hbelow he)
  · intro i o a b hwi he ih
    exact Record.entInv_juxt_at code he hwi ih hact hone hσ hdR HD hnc hrot hS hc1
  · intro i o a b hwi he ih
    exact Record.entInv_mtensor_at code he hwi ih hact hone hσ hdR HD hnc hrot hS hc1
  · intro i o m a hwi he ih
    exact Record.entInv_apply_at code he hwi ih hact hone hσ hdR (hconv i o (Or.inl ⟨m, a, he⟩))
  · intro i o c a hwi he ih
    exact Record.entInv_scalar_at he hwi ih
  · intro i o a b hwi he ih
    exact Record.entInv_mcomp_full_at code he hwi ih hact hone hσ hvR hdR HD hnc hrot hS hext hap (hconv i o (Or.inr ⟨a, b, he⟩))
  · intro i o a k _ he _
    exact Record.entInv_bend_noBend hshape he

end SymPlGH.Paper.Section14Record
