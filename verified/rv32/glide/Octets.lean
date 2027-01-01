import rv32.glide.Run
open P4
namespace GlideRV.Bridge.Glue

private theorem expand (a b c d e f g h : UInt8) (eq :
    a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24 =
    e.toUInt32 ||| f.toUInt32 <<< 8 ||| g.toUInt32 <<< 16 ||| h.toUInt32 <<< 24) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have bit (i : Nat) (hi : i < 32) := congrArg (fun x : UInt32 => x.toBitVec[i]) eq
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
  · have t := bit i (by omega)
    simpa (disch := omega) [hi,show i < 16 by omega,show i < 24 by omega] using t
  · have t := bit (i+8) (by omega)
    simpa (disch := omega) [hi,show ¬i+8 < 8 by omega,show i+8 < 16 by omega,show i+8 < 24 by omega] using t
  · have t := bit (i+16) (by omega)
    simpa (disch := omega) [hi,show ¬i+16 < 16 by omega,show i+16 < 24 by omega] using t
  · have t := bit (i+24) (by omega)
    simpa (disch := omega) [hi,show ¬i+24 < 24 by omega] using t

theorem octets {m n : W → UInt8} {a : W} (eq : load32 m a = load32 n a)
    (i : W) (hi : i < 4) : m (a+i) = n (a+i) := by
  obtain ⟨b,c,d,e⟩ := expand _ _ _ _ _ _ _ _ eq
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [UInt32.lt_iff_toNat_lt,←UInt32.toNat_inj,UInt32.reduceToNat] at hi ⊢
    omega
  rcases cases with rfl|rfl|rfl|rfl
  · rw [UInt32.add_zero];exact b
  · exact c
  · exact d
  · exact e
#print axioms octets
end GlideRV.Bridge.Glue
