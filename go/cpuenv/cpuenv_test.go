package cpuenv

import (
	"maps"
	"testing"
)

func TestRestrict(t *testing.T) {
	has := map[string]bool{"avx": true, "avx2": true, "bmi2": true, "adx": false}
	for _, c := range []struct {
		s    string
		want map[string]bool
	}{
		{"avx,avx2", map[string]bool{"avx": true, "avx2": true, "bmi2": false, "adx": false}},
		{"adx,bmi2", map[string]bool{"avx": false, "avx2": false, "bmi2": true, "adx": false}},
		{"none", map[string]bool{"avx": false, "avx2": false, "bmi2": false, "adx": false}},
	} {
		got, err := restrict(has, c.s)
		if err != nil || !maps.Equal(got, c.want) {
			t.Errorf("restrict(%q) = %v, %v; want %v", c.s, got, err, c.want)
		}
	}
	if _, err := restrict(has, "avx,sse9"); err == nil {
		t.Error("an unknown feature is not an error")
	}
}

func TestApply(t *testing.T) {
	avx, avx2 := true, true
	fs := map[string]*bool{"avx": &avx, "avx2": &avx2}
	if err := Apply(fs, "avx"); err != nil || !avx || avx2 {
		t.Errorf("Apply(avx) = %v; avx %v, avx2 %v", err, avx, avx2)
	}
	if err := Apply(fs, "sse9"); err == nil {
		t.Error("an unknown feature is not an error")
	}
}
