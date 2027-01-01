module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryCharacterReverseQuery

/-!
# The odd quadratic sum of the dephased character block is computable

Lemma 11.4. On the dephased character block, with the odd word fields read from odd
marks, the odd quadratic sum of every residue input is computed by a polynomial-time program
(`exists_oddProgram_of_characterMarks`). It is the odd factor of the residue value
(`residueValue_factor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open scoped Classical BigOperators

abbrev V_prefixSumsPrimaryOdd (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

private def additiveChart (H : Type) : H ≃ Additive H :=
  ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩

section OddProgram

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  {O : TwoPrimaryOriginalBlock D} (F : WholeWordOddFields O)
  {G : Type} [CommGroup G] [Fintype G]

set_option maxHeartbeats 2800000 in
/-- **The odd quadratic sum is computable** (Lemma 11.4). On the dephased character
block, with odd word fields read from odd marks, the odd quadratic sum of every residue input,
over the odd coordinates of all its vertices, is computed by a polynomial-time program. -/
theorem exists_oddProgram_of_characterMarks
    (row : Fin m ≃ G) (col : Fin m ≃ (G →* ℂˣ))
    (wide : 1 < D.period.oddPart)
    (entry : ∀ a b, P.field.complexEmbedding (O.oddBlock a b) = (col b (row a) : ℂ))
    (entryRoots : ∀ a b, O.oddBlock a b ^ D.period.oddPart = 1)
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (oddMark : (side : Bool) → ShoreMark P side → Fin m → P.field.K)
    (oddRoots : ∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ D.period.oddPart = 1)
    (reads : ∀ side word degree a, F.localWeight side word degree a =
      (word.map (fun mark => oddMark side mark a)).prod)
    (left : ∀ word degree, GroupCopyEasyMark
      (fun a : Additive G => P.field.complexEmbedding
          (F.weight false word degree (row.symm a.toMul))))
    (right : ∀ word degree, GroupCopyEasyMark
      (fun a : Additive (G →* ℂˣ) =>
        P.field.complexEmbedding (F.weight true word degree (col.symm a.toMul)))) :
    ∃ program : Program (ResidueInput R) P.field.K (residueInputBits R) (V_prefixSumsPrimaryOdd P.field),
      ∀ input, program.run input = oddGraphValue F input.val := by
  let Dual := G →* ℂˣ
  let : Fintype (Additive G) := Fintype.ofEquiv G (additiveChart G)
  let E := P.field.complexEmbedding
  let Q := P.field.cyclicNetworkCodecPresentation m
  let L := row.trans (additiveChart G)
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ
  let changeShore : Additive G ≃+ Additive Dual :=
    ⟨(additiveChart G).symm.trans (dual.symm.toEquiv.trans (additiveChart Dual)),dual.symm.map_mul⟩
  let rightToOriginal : Fin m ≃ Fin m :=
    L.trans (changeShore.toEquiv.trans ((additiveChart Dual).symm.trans col.symm))
  have rightRead (a : Additive G) :
      rightToOriginal (L.symm a) = col.symm (changeShore a).toMul := by
    simp only [rightToOriginal,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have annihilator (a : Additive G) : D.period.oddPart • a = 0 := by
    change a.toMul ^ D.period.oddPart = 1
    apply (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp
    intro chi
    obtain ⟨i, atRow⟩ := row.surjective a.toMul
    obtain ⟨j, atCol⟩ := col.surjective chi
    apply Units.ext
    rw [← atRow,← atCol,map_pow,map_one,Units.val_pow_eq_pow_val,← entry,←
        map_pow,entryRoots,map_one]
    rfl
  obtain ⟨C, modulus⟩ :=
    FixedAffineProductPresentation.exists_of_annihilator D.period.oddPart (by omega) annihilator
  have commonWide : 1 < C.commonModulus := modulus ▸ wide
  have edgeLive (a b : Fin m) : O.oddBlock a b ≠ 0 := by
    intro absent
    have powered := entryRoots a b
    rw [absent,zero_pow (by omega : D.period.oddPart ≠ 0)] at powered
    exact zero_ne_one powered
  have norm (a b : Fin m) : ‖E (O.oddBlock a b)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := D.period.oddPart)
    · rw [← map_pow,entryRoots,map_one]
    · omega
  let pair (a b : Additive G) := ((changeShore b).toMul a.toMul : ℂ)
  have pairRead (a b : Additive G) :
      E (O.oddBlock (L.symm a) (rightToOriginal (L.symm b))) = pair a b := by
    rw [entry,rightRead,col.apply_symm_apply]
    have back : row (L.symm a) = a.toMul := by simp [L,additiveChart]
    rw [back]
  have quadraticEdge : GroupCopyEasyMark
      (fun p : Additive G × Additive G =>
        E (O.oddBlock (L.symm p.1) (rightToOriginal (L.symm p.2)))) := by
    simp only [pairRead]
    apply groupCopyEasyMark_of_pairing
    · intro a b x
      exact congrArg Units.val (map_mul (changeShore x).toMul a.toMul b.toMul)
    · intro a b x
      have equal := congrArg (fun z : Additive Dual => (z.toMul a.toMul : ℂ))
        (map_add changeShore b x)
      exact equal
    · intro a b
      rw [← pairRead]
      exact norm ..
  have quadraticLeft (word : List (ShoreMark P false)) (degree : ℕ) :
      GroupCopyEasyMark (fun a => E (F.weight false word degree (L.symm a))) :=
    left word degree
  have quadraticRight (word : List (ShoreMark P true)) (degree : ℕ) :
      GroupCopyEasyMark (fun a => E (F.weight true word degree (rightToOriginal (L.symm a)))) := by
    simp only [rightRead]
    exact groupCopyEasyMark_compAddHom (right word degree) changeShore.toAddMonoidHom
  have fullRoots (side : Bool) (mark : ShoreMark P side) (a : Fin m) :
      oddMark side mark a = 0 ∨ oddMark side mark a ^ D.period.fullPeriod = 1 := by
    rcases oddRoots side mark a with zero | power
    · exact Or.inl zero
    · right
      change oddMark side mark a ^ (D.period.twoPeriod*D.period.oddPart) = 1
      rw [Nat.mul_comm,pow_mul,power,one_pow]
  have fullWeight (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ) (a : Fin m) :
      F.weight side word degree a =
        if ∀ i, (word.map (fun mark => numberedMarkTable P side mark i)).prod = 0 then 0
        else (word.map (fun mark => oddMark side mark a)).prod := by
    simp only [WholeWordOddFields.weight,sourceWordValue,reads]
  obtain ⟨leftMenu⟩ := exists_finiteWordMarkMenu C Q L commonWide E
    (numberedMarkTable P false) (oddMark false) (F.weight false)
    D.period.fullPeriod D.period.fullPeriod_pos (fun mark i => roots false mark ⟨.inl i,rfl⟩)
    (fullRoots false) (fullWeight false) (fun word => quadraticLeft word 0)
  obtain ⟨rightMenu⟩ := exists_finiteWordMarkMenu C Q L commonWide E
    (numberedMarkTable P true) (fun mark a => oddMark true mark (rightToOriginal a))
    (fun word degree a => F.weight true word degree (rightToOriginal a))
    D.period.fullPeriod D.period.fullPeriod_pos (fun mark i => roots true mark ⟨.inr i,rfl⟩)
    (fun mark a => fullRoots true mark (rightToOriginal a))
    (fun word degree a => fullWeight true word degree (rightToOriginal a))
        (fun word => quadraticRight word 0)
  obtain ⟨program, exactValue⟩ := exists_oddProgram_of_finiteMenus F C L rightToOriginal
    leftMenu rightMenu edgeLive quadraticEdge quadraticLeft quadraticRight
  exact ⟨program, exactValue⟩

end OddProgram

end SymPlGH.Paper.RealHadamard
