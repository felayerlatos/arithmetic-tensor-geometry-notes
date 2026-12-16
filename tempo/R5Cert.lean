import R5Region02
import R5Region03
import R5Region04
import R5Region05
import R5Region06
import R5Region07
import R5Region08
import R5Region09
import R5Region10
import R5Region11
import R5Region12
import R5Region13
import R5Region14
import R5Region15
import R5Region16
import R5Region17
import R5Region18
import R5Region19
import R5Region20
import R5Region21
import R5Region22
import R5Region23
import R5Region24
import R5Region25
import R5Region26
import R5Region27
import R5Region28
import R5Region29
namespace R5.Witness
theorem valid : Valid book := by
  intro i a b
  by_cases t2 : i=2
  · subst i;exact checked2
  by_cases t3 : i=3
  · subst i;exact checked3
  by_cases t4 : i=4
  · subst i;exact checked4
  by_cases t5 : i=5
  · subst i;exact checked5
  by_cases t6 : i=6
  · subst i;exact checked6
  by_cases t7 : i=7
  · subst i;exact checked7
  by_cases t8 : i=8
  · subst i;exact checked8
  by_cases t9 : i=9
  · subst i;exact checked9
  by_cases t10 : i=10
  · subst i;exact checked10
  by_cases t11 : i=11
  · subst i;exact checked11
  by_cases t12 : i=12
  · subst i;exact checked12
  by_cases t13 : i=13
  · subst i;exact checked13
  by_cases t14 : i=14
  · subst i;exact checked14
  by_cases t15 : i=15
  · subst i;exact checked15
  by_cases t16 : i=16
  · subst i;exact checked16
  by_cases t17 : i=17
  · subst i;exact checked17
  by_cases t18 : i=18
  · subst i;exact checked18
  by_cases t19 : i=19
  · subst i;exact checked19
  by_cases t20 : i=20
  · subst i;exact checked20
  by_cases t21 : i=21
  · subst i;exact checked21
  by_cases t22 : i=22
  · subst i;exact checked22
  by_cases t23 : i=23
  · subst i;exact checked23
  by_cases t24 : i=24
  · subst i;exact checked24
  by_cases t25 : i=25
  · subst i;exact checked25
  by_cases t26 : i=26
  · subst i;exact checked26
  by_cases t27 : i=27
  · subst i;exact checked27
  by_cases t28 : i=28
  · subst i;exact checked28
  by_cases t29 : i=29
  · subst i;exact checked29
  omega
#print axioms valid
end R5.Witness
