module

public import SymPlGH.Decision.Even.CertBankComp

/-!
# The decoders of the unit

Theorem 42.1, test 3 (on each shore a decoder of the unit, with empty input word and
every entry of its single column equal to one; without `N` the block gives `ψ` and one uses the constant
decoder). The sixth further identity of a shape carries the indices, in the decoders of the roles, of the decoder
of the unit of each shore (`UDecRoles`). It has the empty input word, it belongs to its shore, and it is the
constant decoder: its `q × 1` matrix is the column of ones, the sum of the unit columns (`udecIds`). These are the
further identities `udecOf`, with laws `UDecLaws` (`udecLaws_of`, `udecLaws_of_extra`). The further identities of an
even certificate with the decoders of the unit are `moreU := moreT ++ udecOf`, with the bounded specification
`evenSpecU`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec
open SymPlGH.Record.Direct

/-- **The decoders of the unit**: indices in the decoders of the roles, for the shores `L` and `R`. -/
abbrev UDecRoles := ℕ × ℕ

/-- The index of the decoder of the unit of a shore. -/
def UDecRoles.idx (U : UDecRoles) (sh : Bool) : ℕ := if sh then U.2 else U.1

/-- The number carried by the sixth further identity of a shape. -/
def header6 (s : Shape) : ℕ :=
  match s.extra.getD 5 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The indices of the decoders of the unit read from a shape.** -/
def udecRolesOf (s : Shape) : UDecRoles := (Encodable.decode (α := UDecRoles) (header6 s)).getD default

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (U : UDecRoles)

/-- The decoder of the unit of a shore. -/
def udec (sh : Bool) : RoleDecoder := R.decoders.getD (U.idx sh) default

/-- **The identities of the decoders of the unit**: each is the column of ones. -/
def udecIds : List (List MTok × List MTok) :=
  [false, true].map fun sh => (slotTok (udec R U sh).2.2.2, sumToks ((List.range lay.P).map fun x => slotTok (uq s lay x)))

/-- **The decoders of the unit are well formed**: listed decoders of their shores with the empty input word. -/
def udecOK : Bool :=
  rolesOK s lay R && [false, true].all fun sh => decide (U.idx sh < R.decoders.length) &&
    decide ((udec R U sh).2.1 = sh) && decide ((udec R U sh).2.2.1 = [])

/-- **The further identities of the decoders of the unit.** -/
def udecOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if udecOK s lay (rolesOf s) (udecRolesOf s) then udecIds s lay (rolesOf s) (udecRolesOf s) else [badId]

variable (A : ℕ → FM)

/-- **The laws of the decoders of the unit.** -/
structure UDecLaws : Prop where
  mem : ∀ sh, udec R U sh ∈ R.decoders
  shore : ∀ sh, (udec R U sh).2.1 = sh
  word : ∀ sh, (udec R U sh).2.2.1 = []
  const : ∀ sh, ∀ x < lay.P, (evenAug s lay).mat A (udec R U sh).2.2.2 x 0 = 1

variable {s lay R U A}

/-! ### Computability and the branch -/

/-- The sixth header of a shape is read from its sixth extra identity. -/
theorem header6_eq (s : Shape) : header6 s = ((s.extra.getD 5 ([], [])).1.headI).2.2 := by
  unfold header6
  rcases s.extra.getD 5 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header6` is primitive recursive. -/
theorem header6_primrec : Primrec header6 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 5)))))).of_eq fun s => (header6_eq s).symm

/-- The function `udecRolesOf` is primitive recursive. -/
theorem udecRolesOf_primrec : Primrec udecRolesOf :=
  (option_getD.comp (Primrec.decode.comp header6_primrec) (const default)).of_eq fun _ => rfl

/-- **The further identities of the decoders of the unit are primitive recursive.** -/
theorem udecOf_primrec : Primrec fun x : Shape × EvenLayout => udecOf default none x.1 x.2 := by
  have hS : Primrec fun x : Shape × EvenLayout => x.1 := fst
  have hL : Primrec fun x : Shape × EvenLayout => x.2 := snd
  have hR := rolesOf_primrec.comp hS
  have hU := udecRolesOf_primrec.comp hS
  have idx : Primrec fun z : (Shape × EvenLayout) × Bool => (udecRolesOf z.1.1).idx z.2 :=
    (Primrec.ite (Primrec.eq.comp snd (const true)) (snd.comp (hU.comp fst)) (fst.comp (hU.comp fst))).of_eq
      fun _ => rfl
  have dec : Primrec fun z : (Shape × EvenLayout) × Bool => udec (rolesOf z.1.1) (udecRolesOf z.1.1) z.2 :=
    (list_getD default).comp (pr_decoders (hR.comp fst)) idx
  have ok1 : Primrec fun z : (Shape × EvenLayout) × Bool =>
      decide ((udecRolesOf z.1.1).idx z.2 < (rolesOf z.1.1).decoders.length) &&
      decide ((udec (rolesOf z.1.1) (udecRolesOf z.1.1) z.2).2.1 = z.2) &&
      decide ((udec (rolesOf z.1.1) (udecRolesOf z.1.1) z.2).2.2.1 = []) :=
    Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp idx (list_length.comp (pr_decoders (hR.comp fst))))
      (Primrec.eq.decide.comp (fst.comp (snd.comp dec)) snd))
      (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp dec))) (const []))
  have ok : Primrec fun x : Shape × EvenLayout => udecOK x.1 x.2 (rolesOf x.1) (udecRolesOf x.1) :=
    (Primrec.and.comp (pr_rolesOK hR hS hL) (primrec_all (const [false, true]) ok1.to₂)).of_eq fun _ => rfl
  have ids1 : Primrec fun z : (Shape × EvenLayout) × Bool =>
      (slotTok (udec (rolesOf z.1.1) (udecRolesOf z.1.1) z.2).2.2.2,
        sumToks ((List.range z.1.2.P).map fun x => slotTok (uq z.1.1 z.1.2 x))) :=
    Primrec.pair (pr_slotTok (snd.comp (snd.comp (snd.comp dec))))
      (sumToks_pr.comp (list_map (list_range.comp (pr_P (hL.comp fst)))
        (pr_slotTok (pr_uq (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst)) snd)).to₂))
  have ids : Primrec fun x : Shape × EvenLayout => udecIds x.1 x.2 (rolesOf x.1) (udecRolesOf x.1) :=
    (list_map (const [false, true]) ids1.to₂).of_eq fun _ => rfl
  exact (Primrec.ite (Primrec.eq.comp ok (const true)) ids (const [badId])).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the decoders of the unit.** -/
def moreU (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreT c cc s lay ++ udecOf c cc s lay

/-- **The further identities with the decoders of the unit are computable.** -/
theorem moreU_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreU x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      udecOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (udecOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreT_computable h2).of_eq fun _ => rfl

/-- **The even checks are monotone in the further identities**: a certificate passing the checks with more
identities passes them with fewer. -/
theorem evenValid_mono {more₁ more₂ : MoreIds}
    (hsub : ∀ c cc s lay, ∀ e ∈ more₁ c cc s lay, e ∈ more₂ c cc s lay) {c : SheetCode} {cc : Option CycCode}
    {s : Shape} (hv : evenValid more₂ c cc s = true) : evenValid more₁ c cc s = true := by
  simp only [evenValid, evenValidAt, Bool.and_eq_true, List.all_eq_true] at hv ⊢
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hv
  exact ⟨h1, ⟨h2, h3⟩, fun e he => h4 e (hsub _ _ _ _ e he)⟩

/-- **Passing `moreU` passes `moreT`**: the laws `*_of_moreT` hold at a certificate passing `moreU`. -/
theorem evenValid_moreT_of_moreU {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : evenValid moreU c cc s = true) : evenValid moreT c cc s = true :=
  evenValid_mono (fun _ _ _ _ _ he => List.mem_append_left _ he) hv

end SymPlGH.Decision.Even.Cert
